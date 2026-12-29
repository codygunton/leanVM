module

public import ProverAsm.Runtime.X64.GrowOne
import Elf.X64.Sym.Cfg.RtPost
import all ProverAsm.Runtime.X64.GrowOne

/-!
# `RawVec<T>::grow_one`, every copy: the return (x86-64)

`post_ret`: the return's part of `GrowOne.post_step`, alone, so that a proof with another stop at `handle_error` can use it (`Runtime/GrowOneAbort`).
`retLeaf`: the leaf of `postLeaves` that it starts from.
-/

namespace ProverAsm.Runtime.X64.GrowOne

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.Reserve (OutR EntR frameR cut_regionsR not_entR RtAtR apart_of wordAt_at inLim_outR)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- **The return's leaf** after `finish_grow`: the tag is not `1`. -/
def retLeaf : Leaf :=
   { conds := [(.cmp .eq .W32 tagS (.lit 1), false)]
     S :=
      { regs := [some (.var 22), some (.var 1), some (.reg .rcx), some (.reg .rdx), some (.reg .rsi),
          some (.reg .rdi), some (.ptr 0 56), some (.var 7), some (.reg .r8), some (.reg .r9),
          some (.reg .r10), some (.reg .r11), some (.var 12), some (.var 13), some (.var 14),
          some (.var 15)]
        flags :=
          { cf := some (.cmp .addC .W64 (.lit 24) (.ptr 0 8)),
            zf := some (.cmp .eq .W64 (.ptr 0 32) (.lit 0)), sf := some (.msb .W64 (.ptr 0 32)),
            of := some (.cmp .addV .W64 (.lit 24) (.ptr 0 8)) }
        mem := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 22⟩]
        regions := [56, 16]
        known := knownP }
     stop := .ret (.var 16) }

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S size align : Nat} {σ0 : RtState}
  {h : VecHdr} {m0 : MachineData} {n : Nat}

/-- **The return** from the walk after `finish_grow`, whose leaf took the tag `0`. -/
theorem post_ret
    (hpre : GrowOnePreFor size rt S σ0 h m0) (hS48 : 48 ≤ S) (hsz : 2 ≤ size) (hdvd : align ∣ 8)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH (post n) (PostG rt σ0 S size h m0) g st (rtRel (Reserve.RlsR σ0 size h)))
    {st' : MachineState} (h' : retLeaf.Holds ((post n).envAt k g st.data) k st') :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ GrowOnePostFor size align rt S σ0 h m0 st'.data := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp⟩ := pre_partsG hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : ((post n).envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post n) rfl hA.fixed
  have hb1 : ((post n).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  obtain ⟨hm, hc, hpc⟩ := h'
  obtain ⟨hdf, hn, htag⟩ := hA.p
  have hn4 : 4 ≤ (g 20).toNat := by rw [hn]; omega
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        ((post n).envAt k g st.data) = false := hc.1
    have hv : ((post n).envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hal, hH, hby, hlv⟩ := htag.resolve_left fun h => h21 h.1
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) rfl
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) rfl
  have hW : ∀ a, InLim ((post n).envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S size h m0 a :=
    fun a hin => inLim_entG hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 size h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_gotG hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block size = [(g 22, size * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < size * (g 20).toNat := Nat.mul_pos (by omega) (by omega)
  have hbad : ∀ j < size * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block size) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S size h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsG hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, hn,
    by show size * (g 20).toNat < 2 ^ 63; omega,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hal)), ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin =>
      hA.kept.getRt (fun hr => (hW a hin).2 (Or.elim hr .inl fun h => .inr (.inr h))) (hW a hin).1), hm.df.trans hdf⟩
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg rfl ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl (.inl ha)))
    · exact ha.elim
    · rcases ha with ha | ha | ha
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hlo]; omega), hlo] at ha ⊢
        omega
      · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [hblk]
    intro b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun j hj => hk _ (hH.1 j hj), hH.2.1⟩
  · intro j hj
    have hj' : j < size * (g 20).toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj
      exact Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left size (by omega))
    rw [hso _ fun hin => not_entR (hbad j hj') (hW _ hin)]
    exact hby j hj
  · rw [hblk]; exact hlv
  · refine .inr fun b hb' => ?_
    rw [hblk, List.mem_singleton] at hb'
    subst hb'
    exact ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 16)
      ((inRange_nat hnwa).mp hin).1 ((inRange_nat hnwa).mp hin).2
    exact not_entR (hrt'.2.2.2 _ ho) (hraw i hi)
  · rw [hblk]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        stackRegion]
      exact ⟨hnwa, by unfold NoWrap; rw [hlo]; omega, hH.2.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
        stackRegion]
      refine ⟨⟨hapa, apart_of (by omega) hN hraw hbad fun x he hb' => not_entR hb' he⟩,
        apart_of (by omega) hN (P := fun x => (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧
          ¬InRegions (h.block size) x)
          (Q := fun x => σ0.own x ∨ Unm m0 x ∨ InRegions (h.block size) x)
          (fun i hi => ?_) hbad fun x hx hb' => ?_⟩
      · have ht : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - S + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
        exact stack_okG hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'

end

end ProverAsm.Runtime.X64.GrowOne
