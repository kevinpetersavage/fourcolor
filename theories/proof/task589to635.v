(* (c) Copyright 2006-2018 Microsoft Corporation and Inria.                  *)
(* Distributed under the terms of CeCILL-B.                                  *)
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq.
From fourcolor Require Import cfmap cfreducible configurations.
From fourcolor Require Import job589to610 job611to617 job618to622 job623to635.
Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

(******************************************************************************)
(* Reducibility of configurations number 589 to 635, whose indices in         *)
(* the_configs range over segment [588, 635). It's the end of that list.      *)
(******************************************************************************)

Lemma red588to635 : reducible_in_range 588 635 the_configs.
Proof.
have red635: reducible_in_range 635 635 the_configs.
  by apply check_reducible_in_range; left.
CatReducible red588to610 red610to617 red617to622 red622to635 red635.
Qed.
