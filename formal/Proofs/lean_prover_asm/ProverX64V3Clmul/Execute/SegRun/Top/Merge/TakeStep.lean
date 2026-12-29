module

public import ProverX64V3Clmul.Execute.SegRun.Args.MirrorStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TakeEnv

/-!
# `merge`'s links in `segments::run` (x86-64): a leaf of the take

`take_leaf`: any leaf of the walk from `2767` leaves the links taken (`TakenAt`), at the directive it stops at.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel emptyGroupLabel)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)

public section

/-- The bytes `lo` to `hi` of a block, as a range. -/
theorem inRange_part {b a : BitVec 64} {lo hi N : Nat} (hn : b.toNat + N ≤ 2 ^ 64) (hN : hi ≤ N)
    (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    InRange (b + BitVec.ofNat 64 lo) (hi - lo) a := by
  have e : (b + BitVec.ofNat 64 lo).toNat = b.toNat + lo :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  exact (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega)).mpr
    ⟨by rw [e]; exact h1, by rw [e]; omega⟩

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {tb : Option GPowHdr}
  {σ : RtState} {st st1 st2 : MachineState} {it : BitVec 64} {g : Nat → BitVec 64}

/-- **What a leaf of the take writes.** -/
theorem take_writes (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cTake (TakeQ c) g st c.rel) {S : SState}
    (hm : Match (cTake.envAt c.k g st.data) S st1.data) (hS : writesWithin S limT = true) :
    SameOutside st.data.dmem st1.data.dmem (TakeWr c (g 45)) := by
  have hR : cTake.regions g = Top.baseRegions c ++ ((g 45, 584) :: _) := regions_of (C := cTake)
    (rest := [outR, (95, 8), (96, 16), (46, 32), (47, 16)]) hg rfl
  have h0 : (cTake.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) :=
    show (cTake.regions g)[0]? = _ by rw [hR]; rfl
  have h13 : (cTake.envAt c.k g st.data).regions[13]? = some (g 45, 584) :=
    show (cTake.regions g)[13]? = _ by rw [hR]; rfl
  have nw0 : (c.R - 8#64).toNat + 2456 ≤ 2 ^ 64 := hL.noWrap (c.R - 8#64, 2456)
    (List.mem_of_getElem? (i := 0) rfl)
  have nw13 : (g 45).toNat + 584 ≤ 2 ^ 64 := hA.wf.noWrap 13 _ _ h13
  refine (hm.sameOutside_within hA.wf hS).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have fr : ∀ {o k : Nat}, (o, k) ∈ takeW → o + 8 + k ≤ 2456 → (c.R - 8#64).toNat + (o + 8) ≤ a.toNat →
      a.toNat < (c.R - 8#64).toNat + (o + 8 + k) → TakeWr c (g 45) a := fun {o k} ho hk h1 h2 ↦ by
    have h := inRange_part nw0 hk h1 h2
    rw [frame_add, Nat.add_sub_cancel_left] at h
    exact .inl ⟨(o, k), ho, h⟩
  simp only [limT, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    have h := inRange_part nw0 (lo := 0) (hi := 8) (by decide) h1 h2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact .inr (.inl h)
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 88) (k := 8) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 520) (k := 4) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 640) (k := 8) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 680) (k := 4) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 688) (k := 4) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 728) (k := 16) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 912) (k := 4) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
    exact fr (o := 1024) (k := 64) (by decide) (by decide) h1 h2
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h13))
    exact .inr (.inr (inRange_part nw13 (lo := 440) (hi := 472) (by decide) h1 h2))

/-- **A leaf of the take** leaves the links taken, at the directive `i` it stops at (`st2`: the leaf's memory). -/
theorem take_leaf [ObPin] (hL : Layout c) (hK : KitImage c) (h : Mid c s t yp p n j es' bl own ab σ tb st)
    (hW : HeldW c p n j yp st.data.dmem) (hN : NextOut c j st.data.dmem) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cTake (TakeQ c) g st c.rel) {S : SState}
    (hm : Match (cTake.envAt c.k g st.data) S st1.data) (hS : TakeLeaf S) (hd2 : st2.data.dmem = st1.data.dmem)
        (hdf2 : st2.data.df = false)
    (hat : c.At i st2) :
    ∃ (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr)
      (own' : List Region), own' ⊆ own ∧ ctrl.toNat % 16 = 0 ∧ TableHdrAt st.data.dmem (g 45 + 440#64) ctrl T ∧
        TakenAt c i s t yp p n j es' bl own' ab σ tb st.data.dmem ctrl T lvh st2 := by
  obtain ⟨h176, -, h46, -⟩ := hA.p
  have hR : cTake.regions g = Top.baseRegions c ++ ((g 45, 584) :: _) := regions_of (C := cTake)
    (rest := [outR, (95, 8), (96, 16), (46, 32), (47, 16)]) hg rfl
  have h13 : (cTake.envAt c.k g st.data).regions[13]? = some (g 45, 584) :=
    show (cTake.regions g)[13]? = _ by rw [hR]; rfl
  have hb16 : (cTake.envAt c.k g st.data).base 16 = addrOf emptyTableLabel :=
    (Env.base_eq (n := 32) (show (cTake.regions g)[16]? = _ from rfl)).trans h46
  obtain ⟨hw0, hwz⟩ := h.env.env.2.tableWords
  -- a word of the empty table copied
  have cw : ∀ q < 4, ∀ v : BitVec 64,
      WordAt st.data.dmem (addrOf emptyTableLabel + BitVec.ofNat 64 (8 * q)) 8 v.toNat →
      WordAt st1.data.dmem (g 45 + BitVec.ofNat 64 (440 + 8 * q)) 8 v.toNat := fun q hq v hv ↦ by
    refine wordAt_full8 fun u hu ↦ ?_
    have e : (Sym.load 16 (8 * q) 8).eval (cTake.envAt c.k g st.data) = v :=
      (load_of hb16 hv).trans (ProverX64V3Clmul.Trace.ofNat_toNat' v)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 13 _ _ h13 _ (by omega)]
    unfold memByte
    rw [hS.2 q hq u hu, ← e]
  refine h.take hL hK hW hN h176 hat hdf2 (by rw [hd2]; exact hm.kept_ro hA.wf)
    (by rw [hd2]; exact take_writes hL hg hA hm hS.1) ?_ fun q hq ↦ ?_
  · rw [hd2]
    exact cw 0 (by decide) (addrOf emptyGroupLabel)
      (by rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  · have h := cw (q + 1) (by omega) 0#64 (hwz q hq)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    rw [hd2]
    exact h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
