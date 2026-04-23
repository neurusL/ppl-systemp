open Core
open Syntax

open Z3

(* --- Z3 GLOBAL SETUP --- *)
let z3_ctx = mk_context []
let z3_solver = Solver.mk_solver z3_ctx None
let v_sym = Symbol.mk_string z3_ctx "v" (* The reserved variable to describe
{ v : typ | pred(v) }*)

(* Global list to store Verification Conditions (VCs) *)
let vcs : Expr.expr list ref = ref []

(* Helper: Create a fresh Liquid Variable (uninterpreted function) *)
let kappa_count = ref 0
let mk_kappa () =
  incr kappa_count;
  let name = "kappa_" ^ string_of_int !kappa_count in
  FuncDecl.mk_func_decl_s z3_ctx name [Arithmetic.Real.mk_sort z3_ctx] (Boolean.mk_sort z3_ctx)

(* --- DATA STRUCTURES --- *)
module RefinedTyp = struct
  type t = {
    base : Typ.t;
    pred : Expr.expr; 
  }
end

module Statics_error = struct
  type t =
    | Xvar_not_found of Exp.Var.t
    | Xvar_refined_not_found of Exp.Var.t
    | Xnot_an_arrow of Typ.t
    | Xtype_mismatch of { expected : Typ.t; found : Typ.t }
    | Xliquid_violation of string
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
  [@@deriving sexp]

  exception E of t

  let to_string err = Sexp.to_string_hum (sexp_of_t err)
end

open Statics_error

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
  | Tbase _, _
  | _, Tbase _
  | Tarr _, _
  | _, Tarr _
  | Tsum _, _
  | _, Tsum _
  | Tprod _, _
  | _, Tprod _
  | Tdist _, _
  | _, Tdist _ ->
      error ()

let syn_prim_t prim arg_types =
  let open Prim.Op in
  let err () = raise (E (Xprim { prim; args = arg_types })) in
  match (prim, List.map arg_types ~f:Typ.out) with
  | Neg, [ Tbase Bint ] -> Typ.base Bint
  | Neg, [ Tbase Bfloat ] -> Typ.base Bfloat
  | Neg, _ -> err ()
  | Sqrt, [ Tbase Bfloat ] -> Typ.base Bfloat
  | Sqrt, _ -> err ()
  | Plus, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Plus, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Plus, _ -> err ()
  | Minus, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Minus, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Minus, _ -> err ()
  | Times, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Times, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Times, _ -> err ()
  | Div, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Div, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Div, _ -> err ()
  | Mod, [ Tbase Bint; Tbase Bint ] -> Typ.base Bint
  | Mod, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.base Bfloat
  | Mod, _ -> err ()
  | Lt, [ Tbase Bint; Tbase Bint ] -> Typ.bool
  | Lt, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.bool
  | Lt, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Lt, _ -> err ()
  | Lte, [ Tbase Bint; Tbase Bint ] -> Typ.bool
  | Lte, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.bool
  | Lte, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Lte, _ -> err ()
  | Gt, [ Tbase Bint; Tbase Bint ] -> Typ.bool
  | Gt, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.bool
  | Gt, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Gt, _ -> err ()
  | Gte, [ Tbase Bint; Tbase Bint ] -> Typ.bool
  | Gte, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.bool
  | Gte, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Gte, _ -> err ()
  | Eq, [ Tbase Bint; Tbase Bint ] -> Typ.bool
  | Eq, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.bool
  | Eq, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Eq, _ -> err ()
  | Neq, [ Tbase Bint; Tbase Bint ] -> Typ.bool
  | Neq, [ Tbase Bfloat; Tbase Bfloat ] -> Typ.bool
  | Neq, [ Tbase Bstring; Tbase Bstring ] -> Typ.bool
  | Neq, _ -> err ()
  | Concat, [ Tbase Bstring; Tbase Bstring ] -> Typ.base Bstring
  | Concat, _ -> err ()
  | Tostring, [ Tbase Bint ] -> Typ.base Bstring
  | Tostring, [ Tbase Bfloat ] -> Typ.base Bstring
  | Tostring, _ -> err ()
  | Tofloat, [ Tbase Bint ] -> Typ.base Bfloat
  | Tofloat, _ -> err ()
  | Cons, [ t1; t2 ] -> unify (Typ.list (Typ.into t1)) (Typ.into t2)
  | Cons, _ -> err ()
  | Sin, [ Tbase Bfloat ] -> Typ.base Bfloat
  | Sin, _ -> err ()

let dist_type dist =
  let open Prim.Dist in
  let t_int = Typ.base Bint in
  let t_float = Typ.base Bfloat in
  let t_prod l =
    let f (s, t) = (Label.of_string s, t) in
    Typ.prod (Label.Map.of_alist_exn (List.map ~f l))
  in
  match dist with
  | Dbinomial -> (t_prod [ ("p", t_float); ("n", t_int) ], t_int)
  | Dbernoulli -> (t_float, t_int)
  | Dcategorical -> (Typ.list t_float, t_int)
  | Duniform_int -> (t_prod [ ("a", t_int); ("b", t_int) ], t_int)
  | Dnormal -> (t_prod [ ("mu", t_float); ("sigma", t_float) ], t_float)
  | Duniform -> (t_prod [ ("a", t_float); ("b", t_float) ], t_float)
  | Dexponential -> (t_float, t_float)
  | Dgamma -> (t_prod [ ("shape", t_float); ("scale", t_float) ], t_float)
  | Dbeta -> (t_prod [ ("a", t_float); ("b", t_float) ], t_float)

let rec syn_t gamma liquid_env e =
  let open RefinedTyp in

  let lookup x = match Map.find gamma x with Some t -> t | None -> raise (E (Xvar_not_found x)) in
  let bind l =
    let f gamma (x, t) = Map.add_exn gamma ~key:x ~data:t in
    List.fold ~f l ~init:gamma
  in
  
  let v_expr = Expr.mk_const z3_ctx v_sym (Arithmetic.Real.mk_sort z3_ctx) in
  let true_pred = Boolean.mk_true z3_ctx in

  match Exp.out e with
  | Evar x -> 
      let base_t = match Map.find gamma x with Some t -> t | None -> raise (E (Xvar_not_found x)) in
      let refinement = Map.find liquid_env x with Some t -> t | None -> raise (E (Xvar_refined_not_found x)) in
      { base = base_t; pred = refinement }

  | Econst c ->
      let base_t = Typ.base (match c with Cint _ -> Typ.Bint | Cfloat _ -> Typ.Bfloat | Cstring _ -> Typ.Bstring) in
      let pred = match c with
        | Cfloat f -> 
            let f_val = Arithmetic.Real.mk_numeral_s z3_ctx (Float.to_string f) in
            Boolean.mk_eq z3_ctx v_expr f_val
        | Cint n ->
            let n_val = Arithmetic.Integer.mk_numeral_i z3_ctx n in
            Boolean.mk_eq z3_ctx v_expr n_val
        | _ -> true_pred (* we don't refine string constants *)
      in
      { base = base_t; pred = pred }

  | Elam { argv; argt; body } ->
      (* We assign a Liquid Variable kappa to the argument *)
      let kappa = mk_kappa () in
      let z3_argv = Expr.mk_const_s z3_ctx (Exp.Var.to_string argv) (Arithmetic.Real.mk_sort z3_ctx) in
      let kappa_pred = FuncDecl.apply kappa [z3_argv] in
      
      let gamma' = Map.set gamma ~key:argv ~data:argt in
      let l_env' = Map.set liquid_env ~key:argv ~data:kappa_pred in
      
      let body_res = syn_t gamma' l_env' body in
      { base = Typ.arr ~argt ~rest:res.base; pred = true_pred } 
      (* TODO: check it's true pred or not! *)

  | Eapp { func; arg } ->
      let f_refined = syn_t gamma liquid_env func in
      let a_refined = syn_t gamma liquid_env arg in
      let argt, rest =
        match Typ.out f_refined.base with
        | Typ.Tarr { argt; rest } -> (argt, rest)
        | t -> raise (E (Xnot_an_arrow (Typ.into t)))
      in
      let _ = unify argt a_refined.base in
      let _ = add_vc a_refined.pred f_refined.pred in
      { base = rest; pred = true_pred }
      
  | Eprimapp { prim; args } ->
      let arg_types =
        let f = syn_t gamma in
        List.map args ~f
      in
      syn_prim_t prim arg_types
  | Einj { con; typ; arg } ->
      let arg_typ = syn_t gamma arg in
      let () =
        match Map.find typ con with
        | Some t ->
            let _ = unify t arg_typ in
            ()
        | None -> raise (E (Xlabel_missing { label = con; typ = Typ.sum typ }))
      in
      Typ.sum typ
  | Ecase { arg; cases; typ } ->
      let arg_typ = syn_t gamma arg in
      begin match Typ.out arg_typ with
      | Typ.Tsum lmap ->
          let types =
            let f ~key ~data types =
              match Map.find cases key with
              | Some (x, e) ->
                  let t = syn_t (bind [ (x, data) ]) e in
                  t :: types
              | None -> raise (E (Xcase_missing { lable = key; typ = arg_typ }))
            in
            Map.fold lmap ~f ~init:(match typ with None -> [] | Some t -> [ t ])
          in
          begin match types with
          | [] -> raise (E Xcase_type_missing)
          | typ :: types -> List.fold ~init:typ ~f:unify types
          end
      | _ -> raise (E (Xnot_sum arg_typ))
      end
  | Eprod comps -> Typ.prod @@ Map.map comps ~f:(syn_t gamma)
  | Eproj { comp; arg } -> (
      let arg_typ = syn_t gamma arg in
      match Typ.out arg_typ with
      | Typ.Tprod lmap -> begin
          match Map.find lmap comp with
          | Some t -> t
          | None -> raise (E (Xlabel_missing { label = comp; typ = arg_typ }))
        end
      | _ -> raise (E (Xnot_prod arg_typ)))
  | Elet { e1; x; e2 } ->
      let t1 = syn_t gamma e1 in
      syn_t (bind [ (x, t1) ]) e2
  | Enil None -> Typ.polylist
  | Enil (Some t) -> Typ.list t
  | Econs { head; tail } ->
      let t_head = syn_t gamma head in
      let t_tail = syn_t gamma tail in
      unify (Typ.list t_head) t_tail
  | Elrec { arg; base; headv; recv; step } ->
      let t_arg = syn_t gamma arg in
      begin match Typ.out t_arg with
      | Tlist t_elem ->
          let t_base = syn_t gamma base in
          let t_step = syn_t (bind [ (headv, t_elem); (recv, t_base) ]) step in
          unify t_base t_step
      | _ -> raise (E (Xnot_list t_arg))
      end
  | Esamp { addr; dist } -> (
      let () =
        let addr_type = syn_t gamma addr in
        match Typ.out addr_type with Typ.Tbase Bstring -> () | _ -> raise (E (Xnot_string addr_type))
      in
      let t_dist = syn_t gamma dist in
      match Typ.out t_dist with Typ.Tdist t -> t | _ -> raise (E (Xnot_dist t_dist)))
  | Edist dist ->
      let argt, rest = dist_type dist in
      Typ.arr ~argt ~rest:(Typ.dist rest)

let type_exp e =
  try syn_t Exp.Var.Map.empty e
  with E err ->
    let _ = Printf.printf "Type error: %s" (to_string err) in
    exit 1
