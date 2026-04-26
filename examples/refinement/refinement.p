type option = [ Some : float, None : float ]
type boool = [ T : float, F : float ]

let x = Some 0.8 in
let test1 = case x {
    Some p -> sample bernoulli p at "active"
  | None p -> sample bernoulli p at "dead" 
}
in 

let config = { prob = 0.7, trials = 10 } in
let n = config.trials in
let p = config.prob in
let test2 = sample binomial { n = n, p = p } at "weather"
in 

(* should fail *)
(* 
let p_choice = T 0.5 in
let p = case p_choice {
    T v -> 0.5
  | F v -> 1.5
} in
let test3 = sample bernoulli p at "test_branch" 
in
*)

(* takes long time to find a solution *)
let wrapper = fn (p : float) 
    sample bernoulli p at "inner"
in
let test4 = wrapper 0.5
in

(* should fail *)
(*
let weights = Cons(0.5, Cons(-0.1, Nil [float])) in
let test5 = sample categorical weights at "broken_weights"
in 
*)

(* we postpone check for primitive functions to runtime *)
let test6 = sample bernoulli (0.3 + 0.8) at "primitive" 
in

let weights = Cons(0.5, Cons(0.8, Nil[float])) in
let first = rec weights { 
    Nil -> 0.0 
  | Cons(h, r) -> h 
} in
let test7 = sample bernoulli first at "test_list"
in

let binomial_res = rec weights { 
    Nil -> 0 
  | Cons(h, r) -> let flip = sample bernoulli h at "test7" in flip + r
} in

{}