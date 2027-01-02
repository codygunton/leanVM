import Csl2.Pool.Moves

/-!
# The end theorem: at `out` the dispatcher owns all again (adequacy to our `Reach`)
-/

namespace Csl2.Pool

open ProverAsm.Threads

variable {S : Site}

/-- **Adequacy**: every state our machine reaches from the site's start meets the invariant. -/
theorem reach_inv (hS : S.Ok) {S0 St : Sys TL Mem Ent Unit} (h0 : Start S S0) (h : Reach (arch S) S0 St) :
    Inv S (S0.view (arch S) 0) St := by
  induction h with
  | refl => exact inv_start hS h0
  | tail i _ hs ih => exact inv_move hS h0.pre ih (.inl hs)
  | flush i _ hf ih => exact inv_move hS h0.pre ih (.inr hf)

/-- **The site's theorem**: in every state that our machine reaches from the site's start in which thread 0 is at
`out`, thread 0's view meets `Post`, the worker's buffer is empty and the worker quiet, and thread 0's own buffer
holds only its claim's entries. -/
theorem site_out (hS : S.Ok) {S0 St : Sys TL Mem Ent Unit} (h0 : Start S S0) (h : Reach (arch S) S0 St)
    {t : Thr TL} (ht : St.thr 0 = some t) (hout : t.st.pc = 9) : Out S (S0.view (arch S) 0) St :=
  inv_out hS (reach_inv hS h0 h) ht hout

/-- **The worker is confined**: in every reachable state its buffer holds entries on the claim's output bytes only
(its other writes are the locked ones, on the pool's words). -/
theorem worker_confined (hS : S.Ok) {S0 St : Sys TL Mem Ent Unit} (h0 : Start S S0) (h : Reach (arch S) S0 St) :
    ∀ e ∈ (St.buf 1).flatten, ∀ x ∈ e.bytes, S.wr x.1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hP⟩ := reach_inv hS h0 h
  rcases hP with ⟨hP, _⟩ | hP
  · rw [hP.b1]; simp
  · exact hP.wr1

end Csl2.Pool
