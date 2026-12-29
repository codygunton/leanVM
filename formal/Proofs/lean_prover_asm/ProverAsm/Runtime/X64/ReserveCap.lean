module

public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve
import all ProverAsm.Runtime.X64.Reserve
import Elf.X64.Sym.Cfg.RtPost
import ProverAsm.Heavy

/-!
# `do_reserve_and_handle` with an upper bound on the new capacity

`ReservePostFor` says that the new capacity is large enough. A caller that grows one `Vec` many times also needs that
it is not too large: without this it cannot show that the next growth does not overflow. `GrownCap` adds
`cap' ≤ newCap`, the largest of `len + additional`, twice the old capacity and the least capacity.

`reserve_cap_relabel`: each copy of `lean_vm_core`'s code returns grown as `GrownCap`, or stops at `handle_error` with
RDI
not `0`, a failed allocation, when the two bounds hold that exclude an overflow. It is `Reserve.reserve_alloc_relabel`
with the bound; its last walk is `Reserve.post_stepR`'s.
-/

namespace ProverAsm.Runtime.X64.Reserve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.ReserveCore ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

set_option Elab.async false

@[expose] public section

/-- **`do_reserve_and_handle`'s postcondition with an upper bound**: `ReservePostFor`, the new capacity at most
`newCap`'s. -/
def GrownCap [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (m m' : MachineData) : Prop :=
  GrownPost size align rt S σ h (fun c ↦ (reg m .rsi).toNat + (reg m .rdx).toNat ≤ c ∧
    c ≤ newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat size) (reg m .rsi).toNat m m'

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf size align : Nat} {la : Bool} {σ0 : RtState}
  {ρ : Label → Label} {gs : List Label} {h : VecHdr} {m0 : MachineData} {C : Conf}

/-- **After `finish_grow`**: its error stops at `handle_error`; else the `RawVecInner` takes the
new capacity and block, and the function returns, its new capacity at most `newCap`'s. -/
theorem post_stepCap (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0)
    (hhe : ρ handleErrorSym = handleErrorSym)
    (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hS48 : 48 ≤ S) (hsize : 0 < size) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH post (PostQX align rt σ0 S size h m0) g st (rtRel (RlsR σ0 size h))) :
    Eventually C.tr (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ GrownCap size align rt S σ0 h m0 st'.data) ∨
      (AtHandleError st' ∧ (size * (g 20).toNat + align ≤ 2 ^ 63 → reg st'.data .rdi ≠ 0))) st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : (post.envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post) rfl hA.fixed
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  have hw := walk_copy (ρ := ρ) wPost
  simp only [List.map_cons, List.map_nil, Leaf.relabelCall, Stop.relabelCall] at hw
  refine At2.walkR C.lift hp hA (cut_in hpre hS48 hin hreg)
    (cuts := []) (jt := jumpTable code) hw ⟨rfl, trivial, trivial⟩ ?_
  obtain ⟨⟨hdf, hn1, hn4, htag⟩, hle, hX⟩ := hA.p
  refine ⟨?_, ?_, trivial⟩
  · -- `finish_grow`'s error: `handle_error` with its first word (ghost 22) in RDI
    intro st' ⟨hm, hc, hpc⟩
    refine .done _ (.inr ⟨atHandleError_of_call hhe hpc.1, fun hB => ?_⟩)
    have h21 : g 21 = 1#64 := by
      rcases htag with h | ⟨h0, -⟩
      · exact h
      · exfalso
        have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
            (post.envAt k g st.data) = true := hc.1
        have hv : (post.envAt k g st.data).vars 21 = 0#64 := h0
        simp only [SBool.eval, Sym.eval, hv] at hc1
        revert hc1
        decide
    rw [show reg st'.data .rdi = g 22 from hm.regs .rdi (.var 22) rfl]
    exact hX h21 hB
  intro st' ⟨hm, hc, hpc⟩
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (post.envAt k g st.data) = false := hc.1
    have hv : (post.envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hal, hH, hby, hlv⟩ := htag.resolve_left h21
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by (try dsimp only); decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by (try dsimp only); decide +kernel)
  have hW : ∀ a, InLim (post.envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S size h m0 a :=
    fun a hin => inLim_entR hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 size h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_got hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by (try dsimp only); decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by (try dsimp only); decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block size = [(g 22, size * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < size * (g 20).toNat := Nat.mul_pos hsize (by omega)
  have hlen : size * (reg m0 .rsi).toNat ≤ size * (g 20).toNat :=
    Nat.mul_le_mul_left _ (by omega)
  have hbad : ∀ j < size * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block size) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S size h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsR hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, ⟨by show _ ≤ (g 20).toNat; omega, hle⟩,
    by show size * (g 20).toNat < 2 ^ 63; omega, hal, ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin =>
      hA.kept.getRt (fun hr => (hW a hin).2 (Or.elim hr .inl fun h => .inr (.inr h))) (hW a hin).1), hm.df.trans hdf⟩)
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg (by decide) ha with ha | ha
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
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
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
        exact stack_okR hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'

end

/-- **A copy of `do_reserve_and_handle` returns grown, its new capacity at most `newCap`'s, or stops at a failed
allocation**, under the caller's bounds that exclude both overflows. -/
theorem reserve_cap_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpecQ (ρ FinishGrow.fgSym) rt Sf size align) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hB1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64)
    (hB2 : size * newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size + align ≤ 2 ^ 63) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      GrownCap size align rt S σ0 h m0 st.data) ∨ (AtHandleError st ∧ reg st.data .rdi ≠ 0))
      ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ := by
  rw [show Kraken.label! (ρ coreReserveSym) = Host.addrOf k from hp.label (j := 0) rfl]
  have hin : CallIn Conf.all [] σ0 S (resBlocks size h m0) m0 := .all
  have hfg' : FgSpecR Conf.all [] (ρ FinishGrow.fgSym) rt Sf size align := hfg.toR
  rw [← callName_direct (ρ := ρ) (code := code) (i := 24) (l := FinishGrow.fgSym) (by rfl)] at hfg'
  refine Eventually.bindR (entry_stepR (C := Conf.all) hp hin hfg' hS hsize h0 hpre) fun st hst ↦ ?_
  rcases hst with ⟨hov, -⟩ | ⟨g, hA⟩
  · exact absurd hov (by omega)
  · obtain ⟨-, hle, -⟩ := hA.p
    exact (post_stepCap (C := Conf.all) hp hin hhe hpre (by omega) hsize hA).monoR fun _ hs ↦ hs.imp_right
      fun ⟨he, hr⟩ ↦ ⟨he, hr (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) hB2)⟩

end

#guard_axioms reserve_cap_relabel

end ProverAsm.Runtime.X64.Reserve
