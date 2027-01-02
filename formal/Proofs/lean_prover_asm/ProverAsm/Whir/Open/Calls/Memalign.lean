module

public import ProverAsm.Whir.Open.Calls.Malloc
public import ProverAsm.Whir.Open.Calls.Swap
import ProverAsm.Whir.Open.Copy
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A `posix_memalign` of the opening's body

- `memalign_step`: a call of `posix_memalign` from a cut, with its out word in the frame. It returns a code that is not `0` and the held blocks are as they were, or `0` and a new held block whose address is in the out word.
- `memalign_refused`: where a call of the opening's code was refused, the exit that the code then comes to is a named stop.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n N o al : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **`posix_memalign` of `N` bytes at a multiple of `al`**, called from the body, with the out word at the code offset `o`. -/
theorem memalign_step (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hmem : PosixMemalignSpec rt Sr) (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F)
    (h16 : (F + 8) % 16 = 0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "posix_memalign") (ho : o + 8 + 48 ≤ F)
    (hdi : reg st.data .rdi = slot m0 F o) (hsi : reg st.data .rsi = BitVec.ofNat 64 al) (hal : al < 2 ^ 64 ∧ ∃ j, 3 ≤ j ∧ al = 2 ^ j) (hdx : (reg st.data .rdx).toNat = N) (h0 : 0 < N) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Stay ps m0 F n [(o, o + 8)] own st.data st'.data → Reaches st st' → Reaches s0 st' →
<<<<<<< HEAD
      ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ Host.refuses ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' own st'.data) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem (slot m0 F o) 8 q.toNat ∧ q.toNat % 64 = 0 ∧ (q, N) ∉ own ∧
||||||| 98db9c5866
      ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' own st'.data) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem (slot m0 F o) 8 q.toNat ∧ q.toNat % 64 = 0 ∧ (q, N) ∉ own ∧
=======
      ((reg st'.data .rax).setWidth 32 ≠ 0 ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' own st'.data) ∨
        ((reg st'.data .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt st'.data.dmem (slot m0 F o) 8 q.toNat ∧ q.toNat % al = 0 ∧ (q, N) ∉ own ∧
>>>>>>> 8aa2952f0c
          CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' ((q, N) :: own) st'.data) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have V := spot_slot (Sr := Sr) (old := []) H hAr h hF hSr (fun _ hb ↦ absurd hb List.not_mem_nil) ho
  have L := V.lent
  have hin : ∀ q, InRange (slot m0 F o) 8 q → InRegions [(slot m0 F o, 8)] q := fun q hq ↦ ⟨_, List.mem_singleton_self _, hq⟩
  have hnow := fun q hq ↦ L.now H h (by omega) (hin q hq)
  have hmine : ∀ q, InRange (slot m0 F o) 8 q → Mine S ps own m0 q := fun q hq ↦ ((L _ (List.mem_singleton_self _)).2 q hq).1
  have hP : PosixMemalignPre rt Sr σ' st.data ∧ CallRule st.data := by
    refine ⟨⟨h.rtPre H (Sr := Sr) (by omega) hSr, hal.2.imp fun _ h ↦ h.imp_right fun h ↦ by rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal.1, h], ?_, ?_, fun i hi ↦ ?_, fun l hl i hi hx ↦ ?_, hdx ▸ h0⟩, h.rule H h16 (by omega)⟩
    · rw [hdi]; exact (mine_data H h (by omega) hmine).1
    · rw [hdi]; exact (L _ (List.mem_singleton_self _)).1
    · rw [hdi]
      have := hnow _ (inRange_lt' hi)
      exact ⟨this.1, this.2.2.2.1⟩
    · rw [hdi] at hx
      exact (hnow _ hx).2.2.2.2.2 l hl i hi rfl
  have hrun := hmem σ' st.data hP
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, ⟨σ'', hx, _⟩, hdf⟩, hr'⟩ ↦ ?_
  simp only [hdx, hdi, hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal.1] at hx
  have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  rcases hx with ⟨hax, q, hR, hng, hw, hh, hal, hl⟩ | ⟨hax, hR, hl, why⟩
  · refine cont st' σ'' hpc' hsp ⟨hR.1.1, frSame_rt H hAr h hSr hR V.fr, ownSame_rt H h (by omega) hSr hR (fun _ h ↦ h) fun b hb p hp hx ↦ ?_, ps_rt_same H h hSr hR V.ps⟩ hr' (hr.trans hr')
      (.inr ⟨hax, q, hw, hal, ?_⟩)
    · exact h.own_stk H hb hp ((slot_lent H h hF hSr ho).2 p hx)
    have hsrc : ∀ p, InRange q N p → σ'.own p ∨ (st.data.dmem.get? p).isNone := fun p hp ↦ by
      have e : p = q + BitVec.ofNat 64 (p - q).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact (hh.2.2 _ hp).1.imp_right fun h ↦ h.elim id False.elim
    have hnew : (q, N) ∉ own := fun hb ↦ by
      have hp := inRange_self (a := q) (own_live h hb).2.2.2.2.1
      exact h.own_rt hb hp ((hsrc q hp).imp id .inl)
    refine ⟨hnew, h.rtCall (old := []) (new := [(q, N)]) H (by omega) hSr hR hsp' hdf (fun b ↦ by rw [hl]; simp [or_comm]) (fun _ hb ↦ absurd hb List.not_mem_nil) hmine (fun p hp hx ↦ ?_)
      (fun _ h ↦ h.elim) (fun b hb ↦ .inr fun p hp ↦ by rw [List.mem_singleton] at hb; subst hb; exact (hsrc p hp).imp_right .inl)
      (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (List.nodup_cons.mpr ⟨hnew, own_nodup h⟩)⟩
    have hm := (mine_data H h (by omega) hmine).1
    rcases hng p hx with hx | hx
    · exact absurd hx (hnow p hp).1
    · exact absurd hx (not_none_of_some (mapped_in hm hp))
  · refine cont st' σ'' hpc' hsp ⟨hR.1.1, (frSame_rt (L := []) H hAr h hSr hR fun _ _ hw ↦ hw.elim).mono rfl, ownSame_rt H h (by omega) hSr hR (fun _ h ↦ h) fun _ _ _ _ hw ↦ hw, ps_rt_same H h hSr hR fun _ _ hw ↦ hw⟩ hr'
      (hr.trans hr') (.inl ⟨hax, why, ?_⟩)
    exact h.rtCall (old := []) (new := []) H (by omega) hSr hR hsp' hdf (fun b ↦ by rw [hl]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h)

/-- **A refused `posix_memalign`** of the opening's code: the call at directive `i` returned a code that is not `0`, and the run comes to the exit `st`. -/
theorem memalign_refused {k i : Nat} {calls : List LibSite} {c r : MachineState} (hi : (i, some "posix_memalign@GOTPCREL") ∈ callsIn code 0 code.length) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! "posix_memalign")
    (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hcr : Reaches c r) (hpc : r.pc = retOf c.data) (hsp : rspOf r.data = rspOf c.data + 8#64) (h0 : (reg r.data .rax).setWidth 32 ≠ 0) (hrs : Reaches r st)
    (hx : FailStop st) : StageStop (openStage k calls) s0 st :=
  .lib (c := ⟨"posix_memalign", Host.addrOf (k + (i + 1)), fun v ↦ v.setWidth 32 ≠ 0, RefusedExit, fun _ _ ↦ True⟩)
    (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(i, "posix_memalign@GOTPCREL"), List.mem_map.mpr ⟨_, hi, rfl⟩, rfl⟩)) (.inl hx) ⟨c, r, ⟨hr, hc, hret⟩, hcr, hpc.trans hret, hsp, h0, trivial, hrs⟩

#guard_axioms memalign_step
#guard_axioms memalign_refused

end

end ProverAsm.Whir.Open
