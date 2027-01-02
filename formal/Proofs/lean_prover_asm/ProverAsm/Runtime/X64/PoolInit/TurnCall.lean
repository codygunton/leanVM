module

public import ProverAsm.Runtime.X64.PoolInit.TurnState
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The calls of a turn of the spawn loop (x86-64)

- `Eff.keep`: the bytes a call with an effect `Eff` leaves alone;
- `TurnAt.frame_keep`, `TurnAt.blk_keep`, `TurnAt.std_keep`: so the closure's frame, but for the call's out words, the
  turn's blocks that the call does not take, and std's statics;
- `turn_malloc`: a call of `malloc`, whose block the turn then holds.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverX64V3Clmul.KeccakGkr (Frame.of_postRel Frame.get_eq not_isNone_of_isSome scratch_iff)

public section

section

variable [Host] {rt : Runtime} {Sc : Nat} {σ σ1 σ2 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d d' : MachineData} {Bs B R take give : List Topo.Blk} {G : BitVec 64 → Prop}

/-- **A byte a call leaves alone**: data memory that is neither the runtime's nor on the call's stack, not written for the
caller and in no block the call takes. -/
theorem Eff.keep (he : Eff rt Sc σ1 σ2 G take give d d') {q : BitVec 64} (h1 : (d.dmem.get? q).isSome)
    (h2 : ¬ σ1.own q) (h3 : ¬ scratch d Sc q) (h4 : ¬ G q) (h5 : ¬ InBlks take q) :
    d'.dmem.get? q = d.dmem.get? q :=
  (Frame.of_postRel he.post fun _ h ↦ .inr h).get_eq h2 h3 (fun h ↦ h.elim h4 h5) h1

/-- **The closure's frame across a call** entered at its base, but for the call's out words. -/
theorem TurnAt.frame_keep (h : ClosurePre rt Sc σ c P T m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (take ++ B) R d) (hr : rspOf d = fb m)
    (he : Eff rt Sc σ1 σ2 G take give d d') {q : BitVec 64} (hq : InRange (fb m) 744 q) (hG : ¬ G q) :
    d'.dmem.get? q = d.dmem.get? q := by
  have h1 := h.rtp.1.1
  have hs := stack_mine h.rtp (fb_sr0 h.rtp hq)
  have hq0 : InRange (fb m + BitVec.ofNat 64 0) 744 q := by rw [BitVec.add_zero]; exact hq
  have e := (fb_in h.rtp (Nat.le_refl _) (by decide)).1 hq0
  refine Eff.keep he (hi.fr.off q hs.2 hs.1) (frame_own hi.fr hs.1 hs.2) (fun hc ↦ ?_) hG fun ⟨b, hb, hc⟩ ↦
    (hi.blk q ⟨b, List.mem_append_left _ hb, hc⟩).1.1.elim hs.2
      (not_isNone_of_isSome hs.1)
  rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hc
  omega

/-- **The turn's other blocks across a call** entered at the frame's base. -/
theorem TurnAt.blk_keep (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (take ++ B) R d) (hr : rspOf d = fb m)
    (he : Eff rt Sc σ1 σ2 G take give d d') (hG : ∀ q, G q → TurnW Sc tb m q)
    (hB : ∀ q, InBlks B q → ¬ InBlks take q) {q : BitVec 64} (hq : InBlks B q) :
    d'.dmem.get? q = d.dmem.get? q := by
  have h1 := h.rtp.1.1
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨⟨hn, ho, hm⟩, -⟩ := hi.blk q ⟨b, List.mem_append_right _ hb, hin⟩
  refine Eff.keep he hm ho (fun hc ↦ ?_) (fun hg ↦ ?_) (hB q ⟨b, hb, hin⟩)
  · rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hc
    exact (new_off h hs hn).1 ((sr_iff h.rtp).2 (by omega))
  · obtain ⟨-, h4, h5⟩ := turnW_mine h hs (hG q hg)
    exact hn.elim h5 (not_isNone_of_isSome h4)

/-- **std's statics across a call** entered at the frame's base that does not write them. -/
theorem TurnAt.std_keep (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs (take ++ B) R d) (hr : rspOf d = fb m)
    (he : Eff rt Sc σ1 σ2 G take give d d') {q : BitVec 64} (hq : InStatics (spawnStatics tb) q) (hG : ¬ G q) :
    d'.dmem.get? q = d.dmem.get? q := by
  have h1 := h.rtp.1.1
  obtain ⟨-, h2, h3⟩ := turnW_mine h hs (.inr hq)
  refine Eff.keep he (hi.fr.off q h3 h2) (frame_own hi.fr h2 h3) (fun hc ↦ ?_) hG fun ⟨b, hb, hin⟩ ↦
    (hi.blk q ⟨b, List.mem_append_left _ hb, hin⟩).1.1.elim h3 (not_isNone_of_isSome h2)
  rw [scratch_iff (by rw [hr, fb_toNat h.rtp]; omega), hr, fb_toNat h.rtp] at hc
  exact (hs.stdOff q hq).2 ((sr_iff h.rtp).2 (by omega))

end

section Run

variable [Host] {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {Bs R : List Topo.Blk}

/-- **A call of `malloc(N)`** in a turn, entered at the frame's base: the frame, the turn's blocks and the callee-saved
registers are as they were, and the turn holds the new block, unless RAX is `0`. -/
theorem turn_malloc (hmal : MallocSpec rt Sc) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) {N : Nat}
    (h0 : 0 < N) (hN : N < 2 ^ 64) {st : MachineState} (hpc : st.pc = Kraken.label! "malloc")
    (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R st.data) (hr : rspOf st.data = fb m)
    (hdi : reg st.data .rdi = BitVec.ofNat 64 N) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = fb m + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) ∧
      (∀ q, InRange (fb m) 744 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, InBlks Bs q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, InStatics (spawnStatics tb) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∃ σ2 R', (reg st'.data .rax = 0 ∧ TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs Bs R' st'.data ∧ Host.refuses) ∨
        (reg st'.data .rax ≠ 0 ∧
          TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs ((reg st'.data .rax, N) :: Bs) R' st'.data)) st := by
  have hdn : (reg st.data .rdi).toNat = N := by rw [hdi]; exact toNat_ofNat_lt hN
  refine (Spec.apply (hmal σ1) hpc ⟨rtPre_below h.rtp hi.fr hr (Nat.le_refl _), by rw [hdn]; exact h0, (by call_rule hi.df)⟩).mono
    fun st' ⟨hpc', hr', ⟨σ2, hal⟩, hdf⟩ ↦ ?_
  have he := Eff.of_allocated hal hdf
  rw [hdn] at he
  have hi0 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([] ++ Bs) R st.data := hi
  have hno : ∀ q, InBlks Bs q → ¬ InBlks [] q := fun _ _ ↦ not_inBlks_nil
  have hG : ∀ q, NoG q → TurnW Sc tb m q := fun _ h ↦ h.elim
  obtain ⟨R', ht⟩ := hi0.call h hs hr he hG hno
  refine ⟨hpc', by rw [hr', hr], hal.1.1.1, fun q hq ↦ hi0.frame_keep h hr he hq id,
    fun q hq ↦ hi0.blk_keep h hs hr he hG hno hq, fun q hq ↦ hi0.std_keep h hs hr he hq id, σ2, R', ?_⟩
  by_cases hz : reg st'.data .rax = 0
  · simp only [hz, ↓reduceIte, List.nil_append] at ht
    exact .inl ⟨hz, ht, cause_of_null hal.2.1 hz⟩
  · simp only [hz, ↓reduceIte, List.cons_append, List.nil_append] at ht
    exact .inr ⟨hz, ht⟩

end Run

end

#guard_axioms turn_malloc

end ProverAsm.Runtime.X64.PoolInit
