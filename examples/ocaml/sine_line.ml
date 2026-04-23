open Core
open Systemp
open Dynamics

let xs = [ -5.0; -4.0; -3.0; -2.0; -1.0; 0.0; 1.0; 2.0; 3.0; 4.0; 5.0 ]

let sine_line_trace amp =
  let f i x =
    let y = (((0.25 *. x) +. 0.3) *. (1.2 -. amp)) +. (amp *. Float.sin (x +. 3.)) in
    ("y" ^ Int.to_string i, Value.Vconst (Syntax.Exp.Cfloat y))
  in
  let l = List.mapi ~f xs in
  Dynamics.Trace.of_list l

let model = model_of_file "examples/continuous/sine-line.p"
let traces = List.map ~f:(fun amp -> (amp, sine_line_trace amp)) [ 0.0; 0.4; 0.8; 1.2 ]

let n_trials = 100 
let particles_per_trial = 1000

let run_task_5 (amp, obs_trace) =
  let open Syntax in
  let is_line_hits = ref 0 in
  
  for i = 1 to n_trials do
    let res = Systemp.importance_resampling ~model:model ~observations:obs_trace particles_per_trial in
    
    match Trace.lookup res.trace "is_line" with
    | Some (Value.Vconst (Cint 1)) -> 
        is_line_hits := !is_line_hits + 1
    | _ -> ()
  done;

  let prob = (Float.of_int !is_line_hits) /. (Float.of_int n_trials) in
  Printf.printf "Amplitude: %.1f P(is_line = 1): %.4f\n" amp prob

let () = List.iter traces ~f:run_task_5

(*
val run_task_5 : float * Systemp.trace -> unit = <fun>
Amplitude: 0.0  P(is_line = 1): 0.7400
Amplitude: 0.4  P(is_line = 1): 0.4800
Amplitude: 0.8  P(is_line = 1): 0.0200
Amplitude: 1.2  P(is_line = 1): 0.0400
*)

(* while here is the gen function and results
```
xs = collect(-5.0:1.0:5.0)
amplitudes = [0.0, 0.4, 0.8, 1.2]
num_particles = 1000
num_iter = 100

for amp in amplitudes
    ys = [(((0.25 * x) + 0.3) * (1.2 - amp)) + (amp * sin(x + 3.0)) for x in xs]
    traces = [do_inference(combined_model, xs, ys, num_particles) for _=1:num_iter];
    prob = sum([trace[:is_line]==true for trace in traces]) / num_iter # how we calculate the estimated probability
    println("Amplitude", amp, " P(is_line = 1) = ", prob)
end
```
Amplitude0.0 P(is_line = 1) = 0.98
Amplitude0.4 P(is_line = 1) = 0.91
Amplitude0.8 P(is_line = 1) = 0.03
Amplitude1.2 P(is_line = 1) = 0.0

Gen's do_inference is more accurate in the sense it predict amplitude closer to 0 
to be line model with probability closer to 1, and vice versa.
In terms of efficiency, our inference cost ~30 seconds to run while Gen's runs in 
5 seconds.
*)
