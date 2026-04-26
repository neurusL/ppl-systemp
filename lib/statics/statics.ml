open Core
open Syntax
open Z3

(**********************)
(* --- Z3 setup --- *)
let z3_ctx = mk_context []
let z3_solver = Solver.mk_solver z3_ctx None
(* Global list to store Verification Conditions (VCs) *)
let vcs : Expr.expr list ref = ref []
  
(* --- Z3 helpers --- *)
(* Z3 Sorts *)
let real_sort = Arithmetic.Real.mk_sort z3_ctx
let bool_sort = Boolean.mk_sort z3_ctx
let int_sort = Arithmetic.Integer.mk_sort z3_ctx
let string_sort = Seq.mk_string_sort z3_ctx

let mk_real s = Expr.mk_numeral_string z3_ctx s real_sort
let mk_int s = Expr.mk_numeral_string z3_ctx s int_sort

let true_pred = Boolean.mk_true z3_ctx
let false_pred = Boolean.mk_false z3_ctx

let sort_of_base (b : Typ.t_base) : Sort.sort =
  match b with
  | Typ.Bint -> int_sort
  | Typ.Bfloat -> real_sort
  | Typ.Bstring -> string_sort

(* global variable used for set annontation of refinement types *)
let mk_v_expr (b : Typ.t_base) : Expr.expr =
  let v_sym = match b with
  | Typ.Bint -> Symbol.mk_string z3_ctx "VV_INT" 
  | Typ.Bfloat -> Symbol.mk_string z3_ctx "VV_REAL" 
  | Typ.Bstring -> Symbol.mk_string z3_ctx "VV_STRING" 
  in Expr.mk_const z3_ctx v_sym (sort_of_base b)

(* Helper: Create a fresh Liquid Variable (uninterpreted function) *)
let kappa_count = ref 0
let mk_kappa (b : Typ.t_base) : FuncDecl.func_decl =
  incr kappa_count;
  let name = "kappa_" ^ string_of_int !kappa_count in
  let domain_sort = sort_of_base b in
  FuncDecl.mk_func_decl_s z3_ctx name [domain_sort] bool_sort


(**********************)
(* --- Errors --- *)
module Statics_error = struct
  type t =
    | Xvar_not_found of Exp.Var.t
    | Xnot_an_arrow of Typ.t
    | Xtype_mismatch of { expected : Typ.t; found : Typ.t }
    | Xprim of { prim : Prim.Op.t; args : Typ.t list }
    | Xlabel_type of { label : Label.t; expected : Typ.t; found : Typ.t }
    | Xlabel_missing of { label : Label.t; typ : Typ.t }
    | Xnot_sum of Typ.t
    | Xnot_prod of Typ.t
    | Xnot_list of Typ.t
    | Xcase_type_missing
    | Xcase_missing of { lable : Label.t; typ : Typ.t }
    | Xnot_string of Typ.t
    | Xnot_dist of Typ.t
    (* Z3 and Refinement specific errors *)
    | TypeMismatch
    | Xrefinement_unsat
    | Xz3_error of string
  [@@deriving sexp]

  exception E of t

  let to_string err = Sexp.to_string_hum (sexp_of_t err)
end

(* --- Refinement Type --- *)
module RefinementType = struct
  type t =
    | RBase of Typ.t_base * Expr.expr  (* {v: base_type | predicate(v)} *)
    | RArr of { argt : t; rest : t }    (* x:t1 -> t2 *)
    | RDist of t
    | RList of t
    | RProd of t Label.Map.t
    | RSum of t Label.Map.t
    | RPolylist
end

open Statics_error
open RefinementType

(* --- Refinement type helpers --- *)
(* Helpers for converting between standard types and refinement types *)
let rec strip_refinements (rt : RefinementType.t) : Typ.t =
  match rt with
  | RBase (b, _) -> Typ.base b
  | RArr { argt; rest } -> Typ.arr ~argt:(strip_refinements argt) ~rest:(strip_refinements rest)
  | RList t -> Typ.list (strip_refinements t)
  | RDist t -> Typ.dist (strip_refinements t)
  | RProd lmap -> Typ.prod (Map.map lmap ~f:strip_refinements)
  | RSum lmap -> Typ.sum (Map.map lmap ~f:strip_refinements)
  | RPolylist -> Typ.polylist

let rec typ_to_top (typ : Typ.t) : RefinementType.t =
  match Typ.out typ with
  | Typ.Tbase b -> RBase (b, true_pred)
  | Typ.Tarr { argt; rest } -> RArr { argt = typ_to_top argt; rest = typ_to_top rest }
  | Typ.Tlist t -> RList (typ_to_top t)
  | Typ.Tdist t -> RDist (typ_to_top t)
  | Typ.Tprod lmap -> RProd (Map.map lmap ~f:typ_to_top)
  | Typ.Tsum lmap -> RSum (Map.map lmap ~f:typ_to_top)
  | Typ.Tpolylist -> RPolylist

let rec typ_to_bottom (typ : Typ.t) : RefinementType.t =
  match Typ.out typ with
  | Typ.Tbase b -> RBase (b, false_pred)
  | Typ.Tarr { argt; rest } -> RArr { argt = typ_to_bottom argt; rest = typ_to_bottom rest }
  | Typ.Tlist t -> RList (typ_to_bottom t)
  | Typ.Tdist t -> RDist (typ_to_bottom t)
  | Typ.Tprod lmap -> RProd (Map.map lmap ~f:typ_to_bottom)
  | Typ.Tsum lmap -> RSum (Map.map lmap ~f:typ_to_bottom)
  | Typ.Tpolylist -> RPolylist

let rec typ_to_unknown (typ : Typ.t) : RefinementType.t =
  view_to_unknown (Typ.out typ)
and view_to_unknown (view : Typ.view) : RefinementType.t =
  match view with
  | Typ.Tbase b ->
      let kappa_decl = mk_kappa b in
      let v_typed = mk_v_expr b in
      let kappa_app = Expr.mk_app z3_ctx kappa_decl [v_typed] in
      RBase (b, kappa_app)
  | Typ.Tarr { argt; rest } ->
      RArr { 
        argt = typ_to_unknown argt; 
        rest = typ_to_unknown rest 
      }
  | Typ.Tlist t -> RList (typ_to_unknown t)
  | Typ.Tdist t -> RDist (typ_to_unknown t)
  | Typ.Tprod lmap -> RProd (Map.map lmap ~f:typ_to_unknown)
  | Typ.Tsum lmap -> RSum (Map.map lmap ~f:typ_to_unknown)
  | Typ.Tpolylist -> RPolylist

(* --- Forward Analysis--- *)
(* Forward declaration of intersect for union *)
let rec union (t1 : RefinementType.t) (t2 : RefinementType.t) : RefinementType.t =
  let error () = raise (E TypeMismatch) in
  let union_map m1 m2 = Map.mapi m1 ~f:(fun ~key ~data:v1 ->
        match Map.find m2 key with
        | Some v2 -> union v1 v2
        | None -> error ())
  in
  match t1, t2 with
  | RBase (b1, p1), RBase (b2, p2) ->
      if Typ.compare_t_base b1 b2 <> 0 then error ();
      let union_pred = Boolean.mk_or z3_ctx [p1; p2] in
      RBase (b1, union_pred)
  | RArr { argt = a1; rest = r1 }, RArr { argt = a2; rest = r2 } ->
      let argt_intersect = intersect a1 a2 in
      let rest_union = union r1 r2 in
      RArr { argt = argt_intersect; rest = rest_union }
  | RList elem1, RList elem2 -> RList (union elem1 elem2)
  | RDist elem1, RDist elem2 -> RDist (union elem1 elem2)
  | RProd m1, RProd m2 -> RProd (union_map m1 m2)
  | RSum m1, RSum m2 ->  RSum (union_map m1 m2)
  | RPolylist, RPolylist -> RPolylist
  | RPolylist, RList t | RList t, RPolylist -> RList t
  | _, _ -> error ()

and intersect (t1 : RefinementType.t) (t2 : RefinementType.t) : RefinementType.t =
  let error () = raise (E TypeMismatch) in
  let intersect_map m1 m2 = Map.mapi m1 ~f:(fun ~key ~data:v1 ->
        match Map.find m2 key with
        | Some v2 -> intersect v1 v2
        | None -> error ())
  in
  match t1, t2 with
  | RBase (b1, p1), RBase (b2, p2) ->
      if Typ.compare_t_base b1 b2 <> 0 then error ();
      let intersect_pred = Boolean.mk_and z3_ctx [p1; p2] in
      RBase (b1, intersect_pred)
  | RArr { argt = a1; rest = r1 }, RArr { argt = a2; rest = r2 } ->
      let argt_union = union a1 a2 in
      let rest_intersect = intersect r1 r2 in
      RArr { argt = argt_union; rest = rest_intersect }
  | RList elem1, RList elem2 -> RList (intersect elem1 elem2)
  | RDist elem1, RDist elem2 -> RDist (intersect elem1 elem2)
  | RProd m1, RProd m2 -> RProd (intersect_map m1 m2)
  | RSum m1, RSum m2 -> RSum (intersect_map m1 m2)
  | RPolylist, RList _ | RList _, RPolylist -> RPolylist
  | RPolylist, RPolylist -> RPolylist
  | _, _ -> error ()

let rec subtype (t_actual : RefinementType.t) (t_expected : RefinementType.t) =
  let error () = raise (E TypeMismatch) in
  let subtype_map ts_actual ts_expected =
    Map.iteri ts_expected ~f:(fun ~key ~data:t_exp -> 
      match Map.find ts_actual key with 
      | None -> error () 
      | Some t_act -> subtype t_act t_exp
    )
  in
  match t_actual, t_expected with
  | RBase (b1, pred_actual), RBase (b2, pred_expected) ->
      if (Typ.compare_t_base b1 b2 <> 0) then error () else 
      let implication = Boolean.mk_implies z3_ctx pred_actual pred_expected in
      let forall_vc = Quantifier.mk_forall_const z3_ctx [mk_v_expr b1] implication None [] [] None None in
      vcs := (Quantifier.expr_of_quantifier forall_vc) :: !vcs
  | RArr { argt = arg_actual; rest = rest_actual }, 
    RArr { argt = arg_expected; rest = rest_expected } ->
      subtype arg_expected arg_actual; 
      subtype rest_actual rest_expected
  | RList t_actual_elem, RList t_expected_elem ->
      subtype t_actual_elem t_expected_elem
  | RDist t_actual_elem, RDist t_expected_elem ->
      subtype t_actual_elem t_expected_elem
  | RProd map_actual, RProd map_expected ->
      subtype_map map_actual map_expected
  | RSum map_actual, RSum map_expected ->
      subtype_map map_actual map_expected
  | RPolylist, RPolylist | RPolylist, RList _ -> ()   
  | _, _ -> error ()

let rec unify t1 t2 =
  let error () = raise (E (Xtype_mismatch { expected = t1; found = t2 })) in
  let unify_map ts1 ts2 =
    let f ~key ~data = match Map.find ts2 key with None -> error () | Some t -> unify data t in
    Map.mapi ts1 ~f
  in
  let open Typ in
  match (out t1, out t2) with
  | Tbase _, Tbase _ -> if t1 = t2 then t1 else error ()
  | Tarr { argt = a1; rest = r1 }, Tarr { argt = a2; rest = r2 } ->
      let argt = unify a1 a2 in
      let rest = unify r1 r2 in
      arr ~argt ~rest
  | Tsum ts1, Tsum ts2 -> sum (unify_map ts1 ts2)
  | Tprod ts1, Tprod ts2 -> prod (unify_map ts1 ts2)
  | Tdist t1, Tdist t2 -> dist (unify t1 t2)
  | Tlist t1, Tlist t2 -> list (unify t1 t2)
  | Tpolylist, Tpolylist -> polylist
  | Tlist t, Tpolylist | Tpolylist, Tlist t -> list t
  | _, _ -> error ()


(* --- Backward Analysis--- *)
let syn_prim_t prim arg_types =
  let open Prim.Op in
  let err () = raise (E (Xprim { prim; args = arg_types })) in
  match (prim, List.map arg_types ~f:Typ.out) with
  | Neg, [ Tbase Bint ] -> Typ.base Bint
  | Neg, [ Tbase Bfloat ] -> Typ.base Bfloat
  | Sqrt, [ Tbase Bfloat ] -> Typ.base Bfloat
  | Plus, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Plus, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Minus, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Minus, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Times, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Times, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Div, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Div, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Mod, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Mod, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Lt, [ Tbase Bint; Tbase Bint ] | Lt, [ Tbase Bfloat; Tbase Bfloat ] | Lt, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Lte, [ Tbase Bint; Tbase Bint ] | Lte, [ Tbase Bfloat; Tbase Bfloat ] | Lte, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Gt, [ Tbase Bint; Tbase Bint ] | Gt, [ Tbase Bfloat; Tbase Bfloat ] | Gt, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Gte, [ Tbase Bint; Tbase Bint ] | Gte, [ Tbase Bfloat; Tbase Bfloat ] | Gte, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Eq, [ Tbase Bint; Tbase Bint ] | Eq, [ Tbase Bfloat; Tbase Bfloat ] | Eq, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Neq, [ Tbase Bint; Tbase Bint ] | Neq, [ Tbase Bfloat; Tbase Bfloat ] | Neq, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Concat, [ Tbase Bstring; Tbase Bstring ] -> Typ.base Bstring
  | Tostring, [ Tbase Bint ] | Tostring, [ Tbase Bfloat ] -> Typ.base Bstring
  | Tofloat, [ Tbase Bint ] -> Typ.base Bfloat
  | Cons, [ t1; t2 ] -> unify (Typ.list (Typ.into t1)) (Typ.into t2)
  | Sin, [ Tbase Bfloat ] -> Typ.base Bfloat
  | _ -> err ()

let dist_type dist =
  let open RefinementType in
  let v_float = mk_v_expr Typ.Bfloat in
  let v_int = mk_v_expr Typ.Bint in

  let prob_p = Boolean.mk_and z3_ctx [Arithmetic.mk_ge z3_ctx v_float (mk_real "0.0"); Arithmetic.mk_le z3_ctx v_float (mk_real "1.0")] in
  let pos_p = Arithmetic.mk_gt z3_ctx v_float (mk_real "0.0") in
  let ge0_f_p = Arithmetic.mk_ge z3_ctx v_float (mk_real "0.0") in
  let ge0_i_p = Arithmetic.mk_ge z3_ctx v_int (mk_int "0") in

  let r_int = RBase (Typ.Bint, true_pred) in
  let r_int_ge0 = RBase (Typ.Bint, ge0_i_p) in
  let r_float = RBase (Typ.Bfloat, true_pred) in
  let r_prob = RBase (Typ.Bfloat, prob_p) in
  let r_pos_float = RBase (Typ.Bfloat, pos_p) in
  let r_ge0_float = RBase (Typ.Bfloat, ge0_f_p) in

  let r_prod_list l =
    let f (s, t) = (Label.of_string s, t) in
    RProd (Label.Map.of_alist_exn (List.map ~f l))
  in

  match dist with
  | Prim.Dist.Dbinomial -> (r_prod_list [ ("p", r_prob); ("n", r_int_ge0) ], r_int) 
  | Dbernoulli -> (r_prob, r_int)
  | Dcategorical -> (RList r_ge0_float, r_int)
  | Duniform_int -> (r_prod_list [ ("a", r_int); ("b", r_int) ], r_int) 
  | Dnormal -> (r_prod_list [ ("mu", r_float); ("sigma", r_pos_float) ], r_float) 
  | Duniform -> (r_prod_list [ ("a", r_float); ("b", r_float) ], r_float)  
  | Dexponential -> (r_pos_float, r_float)
  | Dgamma -> (r_prod_list [ ("shape", r_pos_float); ("scale", r_pos_float) ], r_float)
  | Dbeta -> (r_prod_list [ ("a", r_pos_float); ("b", r_pos_float) ], r_float)

(* syn refinement type *)
let rec syn_r gamma e =
  let error () = raise (E TypeMismatch) in
  let lookup x = match Map.find gamma x with Some t -> t | None -> raise (E (Xvar_not_found x)) in
  let bind l =
    let f gamma (x, t) = Map.set gamma ~key:x ~data:t in
    List.fold ~f l ~init:gamma
  in

  match Exp.out e with
  | Evar x -> lookup x

  | Econst c ->
      let base_t = match c with Cint _ -> Typ.Bint | Cfloat _ -> Typ.Bfloat | Cstring _ -> Typ.Bstring in
      let pred = match c with 
        | Cint n -> Boolean.mk_eq z3_ctx (mk_int (Int.to_string n)) (mk_v_expr Typ.Bint) 
        | Cfloat f -> Boolean.mk_eq z3_ctx (mk_real (Float.to_string f)) (mk_v_expr Typ.Bfloat) 
        | Cstring _ -> true_pred
      in RBase (base_t, pred)

  | Elam { argv; argt; body } ->
      let argt_refined = typ_to_unknown argt in
      let rest = syn_r (bind [ (argv, argt_refined) ]) body in
      RArr { argt = argt_refined; rest }
  
  | Eapp { func; arg } ->
      let funct_refined = syn_r gamma func in
      let argt_refined = syn_r gamma arg in
      (match funct_refined with
      | RArr { argt; rest } ->
          subtype argt_refined argt; 
          rest
      | _ -> error ())

  | Eprimapp { prim; args } ->
      let arg_types = List.map args ~f:(fun e -> strip_refinements (syn_r gamma e)) in
      typ_to_bottom (syn_prim_t prim arg_types)

  | Einj { con; typ; arg } ->
      let argt_refined = syn_r gamma arg in
      let () = match Map.find typ con with
        | Some t_unrefined -> let _ = unify t_unrefined (strip_refinements argt_refined) in ()
        | None -> raise (E (Xlabel_missing { label = con; typ = Typ.sum typ }))
      in
      let refined_sum_map = Map.mapi typ ~f:(fun ~key ~data:branch_unrefined_t ->
            if (Poly.(=) key con) then argt_refined else typ_to_bottom branch_unrefined_t)
      in RSum refined_sum_map
  
  | Ecase { arg; cases; typ } ->
      let argt_refined = syn_r gamma arg in
      (match argt_refined with
      | RSum lmap ->
          let branch_types = Map.fold lmap ~init:[] ~f:(fun ~key ~data types ->
              match Map.find cases key with
              | Some (x, e) -> (syn_r (bind [ (x, data) ]) e) :: types
              | None -> raise (E (Xcase_missing { lable = key; typ = strip_refinements argt_refined })))
          in
          let final_types = match typ with None -> branch_types | Some t -> (typ_to_top t) :: branch_types in
          (match final_types with
          | [] -> raise (E Xcase_type_missing)
          | first :: rest -> List.fold rest ~init:first ~f:union)
      | _ -> raise (E (Xnot_sum (strip_refinements argt_refined))))
  
  | Eprod comps -> RProd (Map.map comps ~f:(syn_r gamma))

  | Eproj { comp; arg } -> 
      let argt_refined = syn_r gamma arg in
      (match argt_refined with
      | RProd lmap -> (match Map.find lmap comp with
          | Some t -> t
          | None -> raise (E (Xlabel_missing { label = comp; typ = strip_refinements argt_refined })))
      | _ -> raise (E (Xnot_prod (strip_refinements argt_refined))))
  
  | Elet { e1; x; e2 } ->
      let t1 = syn_r gamma e1 in
      syn_r (bind [ (x, t1) ]) e2
  
  | Enil None -> RPolylist
  | Enil (Some t) -> RList (typ_to_bottom t)

  | Econs { head; tail } ->
      let t_head = syn_r gamma head in
      let t_tail = syn_r gamma tail in
      union (RList t_head) t_tail

  | Elrec { arg; base; headv; recv; step } ->
      let argt_refined = syn_r gamma arg in
      (match argt_refined with
      | RList t_elem ->
          let t_base = syn_r gamma base in
          let t_unknown = typ_to_unknown (strip_refinements t_base) in
          subtype t_base t_unknown;
          let t_step = syn_r (bind [ (headv, t_elem); (recv, t_unknown) ]) step in
          subtype t_step t_unknown;
          t_unknown
      | _ -> raise (E (Xnot_list (strip_refinements argt_refined))))

  | Esamp { addr; dist } -> 
      let addr_type = strip_refinements (syn_r gamma addr) in
      (match Typ.out addr_type with Typ.Tbase Bstring -> () | _ -> raise (E (Xnot_string addr_type)));
      let t_dist_refined = syn_r gamma dist in
      (match t_dist_refined with RDist t -> t | _ -> raise (E (Xnot_dist (strip_refinements t_dist_refined))))

  | Edist dist ->
      let arg_refined, res_refined = dist_type dist in
      RArr { argt = arg_refined; rest = RDist res_refined }

(* syn type *)
let syn_t gamma e =
  vcs := []; 
  Solver.reset z3_solver;

  let t = syn_r gamma e in

  (* send to solver *)
  Solver.add z3_solver !vcs;  
  match Solver.check z3_solver [] with
  | SATISFIABLE -> strip_refinements t
  | UNSATISFIABLE -> raise (E Xrefinement_unsat)
  | UNKNOWN -> 
      (* raise (E (Xz3_error "Z3 was unable to determine satisfiability (UNKNOWN)")) *)
      (* let's postpine check to runtime, instead of crashing *)
      strip_refinements t

let type_exp e =
  try syn_t Exp.Var.Map.empty e
  with E err ->
    let _ = Printf.printf "Type error: %s" (to_string err) in
    exit 1
