module

public import ProverX64V3Clmul.Shim.Start.FGKit

/-!
# `start`'s phases F and G: a callee's call, at its contract

`plain_call`: a leaf calling a callee whose post is the runtime's `RtPost` writing the call's frame
ranges or fresh bytes `T`, owning nothing new but what was not data memory, handing out the blocks
`new` (a function of the memory after it); its return at `B` with `SBase` for the blocks `start`
owned and `new`, given `SBase` and the memory at the call, and what the call kept:
the frame outside its ranges and the leaf's, the blocks outside `T`, the held bytes off the frame.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk)

@[expose] public section

section
variable [Host] {c : SC}

/-- A byte in a cut's frame ranges (`limOk`, region `0`) is the frame's. -/
theorem inLim0_frame {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) (h0 : ∀ q ∈ lim, q.1 = 0) (h : SHyp c) {a : BitVec 64}
    (ha : InLim (A.env g d ret) lim a) : InFrame c a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hql := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hql
  have hq0 := h0 q hq
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  rw [hq0, base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have hsz : q.2.2 ≤ fsz + 8 := by
    have := hql.2
    rw [hq0, sizeAt_base hrs (by decide)] at this
    exact this
  have := h.rsp
  have hbt := SC.base_toNat h
  show InRange c.base (fsz + 8) a
  rw [inRange_iff (by omega)]
  omega

/-- **A call at its contract**, from a leaf of `A` (its writes in `limOk` ranges) to `B`. -/
theorem plain_call (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s) {todo : List HeapBlock}
    (hb : SBase c todo s.data)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {l : Label}
    {i : Nat} (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp0 : S.reg .rsp = some (.ptr 0 0))
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pc σ) (Qc σ)) (hi : B.i = i)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B 6 S lim clim [] = true)
    (hB6 : B.rs.length ≤ 6) (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hclim : limOk A clim = true) (hclim0 : ∀ q ∈ clim, q.1 = 0)
    {T : BitVec 64 → Prop} (hT : ∀ a, T a → c.rc.Fresh a) (new : MachineData → List HeapBlock)
    (hPc : ∀ σ, RtNow c.rc σ s1.data.dmem → TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
      RtPre c.rt c.S σ s1.data → s1.data.df = false → Kept c.m0.dmem s1.data.dmem →
      rspOf s1.data = c.base →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) →
      AgreeOn c.m0.dmem s1.data.dmem (staticsIn c.m0.dmem) →
      Pc σ s1.data ∧ ∀ m', Qc σ s1.data m' → m'.df = false ∧ HoleKept s1.data m' ∧
        ∃ (σ' : RtState) (W : BitVec 64 → Prop),
          RtPost c.rt c.S σ σ' W s1.data m' ∧
          (∀ a, W a → InLim (A.envAt c.k g s.data) clim a ∨ T a) ∧
          (∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone) ∧
          σ'.live = new m' ++ σ.live ∧ (new m').Nodup ∧
          (∀ b ∈ new m', 0 < b.2 ∧ ∀ i < b.2,
            σ.own (b.1 + BitVec.ofNat 64 i) ∨ (s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone))
    (hP : ∀ (σ : RtState) (d2 : MachineData), SBase c todo s1.data →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) →
      SBase c (todo ++ new d2) d2 →
      (∀ a, InFrame c a → ¬ InLim (A.envAt c.k g s.data) clim a →
        ¬ InLim (A.envAt c.k g s.data) lim a → d2.dmem.get? a = s.data.dmem.get? a) →
      (∀ b ∈ todo, ∀ j < b.2, ¬ T (b.1 + BitVec.ofNat 64 j) →
        d2.dmem.get? (b.1 + BitVec.ofNat 64 j) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 j)) →
      (∀ a, c.Held a → ¬ InFrame c a → ¬ T a → ¬ InLim (A.envAt c.k g s.data) lim a →
        d2.dmem.get? a = s.data.dmem.get? a) →
      Qc σ s1.data d2 → P' (gC σs res resM (A.envAt c.k g s.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw hlim hb
  have hb1c := hb1
  have hag1 := hb1.2.2.2.2
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv⟩, hin1, hhole1, -⟩ := hb1
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm hrsp0
  obtain ⟨hPc1, hQ⟩ := hPc σ hn ht (rtpre_of h hn hk1 hrsp1) hdf1 hk1 hrsp1 hsame hag1
  refine call_step h hrs hlab hA hheld hm hpc (todo := []) hn hk1 hrsp1 (hspec σ) hPc1 hi
    (G := T) hT hok hB6 hBal hBbd hcv fun s2 hq ↦ ?_
  obtain ⟨hdf2, hH2, σ', W, hrp, hW, hown, hlive, hnd, hnew⟩ := hQ s2.data hq
  have hW' : ∀ a, W a → InFrame c a ∨ T a := fun a ha ↦
    (hW a ha).imp (inLim0_frame hrs hA.fixed hclim hclim0 h) id
  refine ⟨σ', W, hrp, hW, hown, fun b hb ↦ (List.not_mem_nil hb).elim, fun _ _ _ ↦ ?_⟩
  have hbase := base_call h hn ht hlv hin1 hk1 hrsp1 hrp hdf2 hW' hT hown hlive hnd hnew
    (hhole1.trans hH2) hag1
  refine hP σ s2.data hb1c hsame hbase (fun a ha hnc hnl ↦ ?_) (fun b hbm j hj hnT ↦ ?_)
    (fun a ha hnf hnT hnl ↦ ?_) hq
  · rw [call_frame h hn hk1 hrsp1 hrp ha fun hwa ↦ (hW a hwa).elim hnc fun hTa ↦
      (held_inFrame h ha).not_fresh (hT a hTa)]
    exact hsame a hnl
  · obtain ⟨hl, hf, -, -⟩ := ht.2 b hbm
    rw [hrp.2.2.2.1 _ fun hx ↦ ?_]
    · exact hsame _ (fresh_not_lim h hrs hA.fixed hlim (hf j hj))
    rcases hx with hx | hx | hx | hx
    · exact hn.2.1.1 b hl j hj hx
    · exact below_not_fresh h (scratch_below hrsp1 hx) (hf j hj)
    · rcases hW' _ hx with hx | hx
      · exact (held_inFrame h hx).not_fresh (hf j hj)
      · exact hnT hx
    · have := (hn.2.1.2.2 b hl).1 j hj
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
  · rw [call_keep hn hk1 hrsp1 hrp ha.not_fresh ha.2.2.1 fun hwa ↦ (hW' a hwa).elim hnf hnT]
    exact hsame a hnl

end

end

end ProverX64V3Clmul.Shim.Start
