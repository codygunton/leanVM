module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Model
public import ProverX64V3Clmul.Execute.SegRun.Frame
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the rounds: `RoundsSpec`

`keccak_f` of the lanes at `848(%rsp)`, from the input's end (5769, `Rounds` of the lanes) to the
base (6260, `Rounds` of `keccakF1600` of them). The loop's invariant at its head (5836) after `j`
iterations is `Head j`: the rounds' state with the entry's lanes still at `848(%rsp)`, the counter
`8 + 16 j` at `48(%rsp)`, the lanes after `2 j` rounds (`st`) at `headL` and their parities at
`headP`.

- `prologue`: from 5769, the walk `wP` to the head with `Head 0`;
- `iter`: one iteration from `Head j`, `j < 12`: `wA`, the first round, to 6027, then `wB`, the
  second, back to the head with `Head (j + 1)` while `j + 1 < 12`, else (`j = 11`) through the
  epilogue to 6260 with `keccakF1600` of the lanes at `848(%rsp)` (`st_twelve`);
- `loop`: the iterations from `Head j`, by induction on the iterations left;
- `rounds_spec`: `RoundsSpec`.

The round constants are read from their label (`RcAt`, `rcAt_of`), iteration `j`'s pair at region
1 of the head's and the middle's environments. No path of the rounds branches but the loop's back
edge: there is no panic site and no stop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Keccak.X64 (NF)
open ProverAsm.Model.Keccak (parities u64Ops)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Input (FrOff fwOk avoids)

@[expose] public section

/-- **At the loop's head after `j` iterations** (5836): the rounds' state with the entry's lanes at
`848(%rsp)`, the counter `8 + 16 j` at `48(%rsp)`, the lanes after `2 j` rounds at `headL`, their
parities at `headP`. -/
structure Head [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (out : Nat) (w : List Nat × UInt64) (s : SegMem GPow) (j : Nat)
    (m : MachineData) : Prop
    extends Rounds c la hk ks lanes out w s lanes m where
  ctr : WordAt m.dmem (c.R + BitVec.ofNat 64 48) 8 (8 + 16 * j)
  lanesAt : At c.R m headL headP (st lanes j)

end

public section

/-! ## The cuts' facts -/

theorem gOk_head : gOk headLocs = true := by decide +kernel
theorem gOk_mid : gOk midLocs = true := by decide +kernel
theorem frame_headL : ∀ i (h : i < 25), headL[i].inFr = true := by decide +kernel
theorem frame_headP : ∀ x (h : x < 5), headP[x].inFr = true := by decide +kernel
theorem frame_midL : ∀ i (h : i < 25), midL[i].inFr = true := by decide +kernel
theorem frame_midP : ∀ x (h : x < 5), midP[x].inFr = true := by decide +kernel
theorem headL_mem : ∀ i (h : i < 25), headL[i] ∈ headLocs := by decide +kernel
theorem headP_mem : ∀ x (h : x < 5), headP[x] ∈ headLocs := by decide +kernel
theorem midL_mem : ∀ i (h : i < 25), midL[i] ∈ midLocs := by decide +kernel
theorem midP_mem : ∀ x (h : x < 5), midP[x] ∈ midLocs := by decide +kernel
theorem midDup_mem : ∀ p ∈ midDup, Loc.r p.2.1 p.2.2 ∈ midLocs ∧ p.1 + 16 ≤ 2808 := by
  decide +kernel

/-- The writes' ranges lie in the handler's (`fw`), off the rows' area. -/
theorem fwOk_limX : fwOk (limX.map (·.2)) = true := by decide +kernel
theorem fwOk_limL : fwOk (limL.map (·.2)) = true := by decide +kernel
theorem fwOk_limA : fwOk (limA.map (·.2)) = true := by decide +kernel

/-- The writes keep the words the later pieces read. -/
theorem kept_limX : keptOk (limX.map (·.2)) = true := by decide +kernel
theorem kept_limL : keptOk (limL.map (·.2)) = true := by decide +kernel
theorem kept_limA : keptOk (limA.map (·.2)) = true := by decide +kernel

/-- The loop's writes keep the lanes at `848(%rsp)`; the first round's, the counter. -/
theorem lanes_limL : ∀ i < 25, avoids (limL.map (·.2)) (848 + 8 * i) 8 = true := by decide +kernel
theorem lanes_limA : ∀ i < 25, avoids (limA.map (·.2)) (848 + 8 * i) 8 = true := by decide +kernel
theorem ctr_limA : avoids (limA.map (·.2)) 48 8 = true := by decide +kernel

theorem limX_zero : ∀ q ∈ limX, q.1 = 0 := by decide +kernel
theorem limL_zero : ∀ q ∈ limL, q.1 = 0 := by decide +kernel
theorem limA_zero : ∀ q ∈ limA, q.1 = 0 := by decide +kernel

/-! ## Environments -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {d : MachineData}

omit [Kraken.Labels] in
/-- **A leaf's writes in region 0's ranges `lim`** (the frame from `R - 8`) are `FrOff`'s. -/
theorem frame_writes {c : OpCtx} (hb0 : env.regions[0]? = some (c.R - 8#64, 2808))
    (h8 : 8 ≤ c.R.toNat) {lim : List (Nat × Nat × Nat)} (h0 : ∀ q ∈ lim, q.1 = 0) {a : BitVec 64}
    (ha : ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    FrOff c (lim.map (·.2)) a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := ha
  rw [h0 p hp, hb0] at hb
  cases hb
  have e : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  rw [e] at h1 h2
  exact .inr ⟨p.2, List.mem_map.2 ⟨p, hp, rfl⟩, h1, h2⟩

/-- **A frame word a leaf wrote whole.** -/
theorem slot_word (hm : Match env S d) {R : BitVec 64}
    (hb0 : env.regions[0]? = some (R - 8#64, 2808)) {o : Nat} (ho : o + 16 ≤ 2808) {e : Sym}
    (h : slotIs S o e = true) : WordAt d.dmem (R + BitVec.ofNat 64 o) 8 (e.eval env).toNat := by
  have hw : ∀ t < 8, findWrite 0 (o + 8 + t) S.mem = some (e, t) := fun t ht ↦ by
    have := List.all_eq_true.1 h t (List.mem_range.2 ht)
    simpa using this
  have := Input.write_word hm hb0 (o := o + 8) (by omega) hw
  rwa [Input.frame_addr] at this

/-- **A copy of a register in a frame word**, from a leaf. -/
theorem dup_word (hm : Match env S d) {R : BitVec 64}
    (hb0 : env.regions[0]? = some (R - 8#64, 2808)) {o : Nat} (ho : o + 16 ≤ 2808) {r : Reg64}
    (h : (locOut S (.s o) != none && locOut S (.s o) == S.reg r) = true) :
    WordAt d.dmem (R + BitVec.ofNat 64 o) 8 (d.regs.get64 r).toNat := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨hn, heq⟩ := h
  by_cases hsl : slotIs S o (slotSym S o) = true
  · have h1 : locOut S (.s o) = some (slotSym S o) := by simp [locOut, hsl]
    rw [h1] at heq
    rw [hm.regs r _ heq.symm]
    exact slot_word hm hb0 ho hsl
  · exact absurd (by simp [locOut, hsl]) hn

/-- RSP at a cut: region 0's `8`, the frame's base `R - 8` plus 8. -/
theorem rsp_eval {R : BitVec 64} (hb0 : env.regions[0]? = some (R - 8#64, 2808)) :
    (Sym.ptr 0 8).eval env = R :=
  (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)

/-- The counter `16` more. -/
theorem ctrS_eval {j : Nat} (h : env.load 0 56 8 = BitVec.ofNat 64 (8 + 16 * j)) :
    ctrS.eval env = BitVec.ofNat 64 (24 + 16 * j) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (env.load 0 56 8) = _
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [h, ← BitVec.ofNat_add]
  congr 1
  omega

omit [Kraken.Labels] in
/-- A value of `24 + 16 j`, `j < 12`, is below `2^64`. -/
theorem ctr_lt {j : Nat} (hj : j < 12) : 24 + 16 * j < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (show 24 + 16 * j < 2 ^ 8 by omega)
    (Nat.pow_le_pow_right (by decide) (by decide))

/-- **The back edge's test**: the counter after the iteration not `200`. -/
theorem backC_eval {j : Nat} (hj : j < 12) (h : env.load 0 56 8 = BitVec.ofNat 64 (8 + 16 * j)) :
    backC.eval env = !decide (24 + 16 * j = 200) := by
  show (!(SBool.cmp .eq .W64 ctrS (.lit 200)).eval env) = _
  rw [Input.eq64_eval (ctrS_eval h) rfl (ctr_lt hj) (by decide)]

/-- **The counter plus the table** is the round constants' pair plus 8. -/
theorem rcIdx_eval {j : Nat}
    (h : env.load 0 56 8 = BitVec.ofNat 64 (8 + 16 * j)) (hb1 : env.base 1 = rcBase j) :
    rcIdx.eval env = env.base 1 + BitVec.ofInt 64 8 := by
  show BinOp.apply .add .W64 (env.load 0 56 8) ProverAsm.Statement.TranscriptTier.rcAddr = _
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [h, hb1, rcBase, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from BitVec.ofInt_natCast 64 8,
    BitVec.ofNat_add]
  ring

end

section
variable [Kraken.Labels] {Ls : List Loc} {R : BitVec 64} {j : Nat} {d : MachineData} {X : Cut2}

/-- **A cut over the frame and the round constants' pair is well formed**: the frame and the
pair data memory, not wrapping, the frame apart from the pair. -/
theorem wf_cut {ret : BitVec 64} (hrs : X.rs = [frameR, (18, 16)]) (hro : X.ro = [1])
    (hF : Input.FrameMem R d.dmem) (hm1 : Mapped d.dmem (rcBase j) 16)
    (hnw1 : NoWrap (rcBase j) 16) (hap : Apart (R - 8#64) 2808 (rcBase j) 16) :
    (X.env (gLoc Ls R (rcBase j) d) d ret).WFRo := by
  have e0 := env_reg0 (Ls := Ls) (R := R) (rcb := rcBase j) (d := d) (ret := ret) hrs
  have e1 := env_reg1 (Ls := Ls) (R := R) (rcb := rcBase j) (d := d) (ret := ret) hrs
  have hlen : (X.env (gLoc Ls R (rcBase j) d) d ret).regions.length = 2 := by
    show (X.rs.map fun p ↦ (gLoc Ls R (rcBase j) d p.1, p.2)).length = 2
    rw [hrs]
    rfl
  refine Env.wf_of_ro ?_ ?_
  · show AllOf _ (X.rs.map fun p ↦ (gLoc Ls R (rcBase j) d p.1, p.2))
    rw [hrs]
    exact ⟨⟨(show Mapped d.dmem (R - 8#64) 2808 from hF.mapped),
      (show NoWrap (R - 8#64) 2808 from hF.noWrap)⟩,
      ⟨(show Mapped d.dmem (rcBase j) 16 from hm1), (show NoWrap (rcBase j) 16 from hnw1)⟩, trivial⟩
  · intro r r' b b' n n' hro' hne h1 h2
    have hr : r < 2 := by have := (List.getElem?_eq_some_iff.mp h1).1; omega
    have hr' : r' < 2 := by have := (List.getElem?_eq_some_iff.mp h2).1; omega
    interval_cases r <;> interval_cases r'
    · exact absurd rfl hne
    · rw [e0] at h1
      rw [e1] at h2
      cases h1
      cases h2
      exact hap
    · exact absurd (show (1 : Nat) ∈ (X.env (gLoc Ls R (rcBase j) d) d ret).roRegions by
        show 1 ∈ X.ro
        rw [hro]
        exact List.mem_singleton_self _) hro'
    · exact absurd rfl hne

/-- **A cut over the locations `Ls` holds**: RSP `R`, each register location its ghost, the
copies `words` the registers' values, the counter `8 + 16 j` (`rcIdx`). -/
theorem match_cut (hrs : X.rs = [frameR, (18, 16)]) (hg : gOk Ls = true)
    (hregs : X.regs = (.rsp, .ptr 0 8) :: regsOf Ls) (hal : X.aliases = [(rcIdx, 1, 8)])
    (hv : X.vregs = []) (hb : X.bounds = []) (hl : X.labels = [])
    (hwords : ∀ w ∈ X.words, w.r = 0 ∧ w.n = 8 ∧ ∃ o r jv, w.off = o + 8 ∧ w.v = .var jv ∧
      Loc.r r jv ∈ Ls ∧ WordAt d.dmem (R + BitVec.ofNat 64 o) 8 (d.regs.get64 r).toNat)
    (hrsp : rspOf d = R) (hctr : WordAt d.dmem (R + BitVec.ofNat 64 48) 8 (8 + 16 * j)) :
    Match (X.env (gLoc Ls R (rcBase j) d) d 0) X.S d := by
  have e0 := env_reg0 (Ls := Ls) (R := R) (rcb := rcBase j) (d := d) (ret := 0) hrs
  have hb0 : (X.env (gLoc Ls R (rcBase j) d) d 0).base 0 = R - 8#64 := Env.base_eq e0
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by rw [hl] at hp; cases hp)
    (fun p hp ↦ ?_) (fun p hp ↦ by rw [hv] at hp; cases hp) (fun p hp ↦ by rw [hb] at hp; cases hp)
  · rw [hregs] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hrsp.trans (rsp_eval e0).symm
    · obtain ⟨l, hl, he⟩ := List.mem_filterMap.1 hp
      cases l with
      | r r jv =>
        cases he
        exact (gLoc_reg hg hl).symm
      | s o => cases he
  · obtain ⟨hr0, hn, o, r, jv, hoff, hval, hmem, hw8⟩ := hwords w hw
    rw [hr0, hb0, hoff, hval]
    rw [hn] at hi
    show d.dmem.get? (R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) =
      some (Sym.byteOf (gLoc Ls R (rcBase j) d jv) i)
    rw [gLoc_reg hg hmem]
    exact ProverX64V3Clmul.Execute.LoopEnv.known_of_wordAt
      (ProverX64V3Clmul.Execute.SegWalk.FrameAddress.frameW hw8) rfl hi
  · rw [hal] at hp
    rcases List.mem_singleton.1 hp with rfl
    refine rcIdx_eval (j := j) ?_ (Env.base_eq (env_reg1 hrs))
    exact ProverX64V3Clmul.Execute.LoopEnv.load_of_wordAt hb0
      (ProverX64V3Clmul.Execute.SegWalk.FrameAddress.frameW hctr)

end

/-! ## The iterations -/

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
  {lanes : KeccakState} {w : List Nat × UInt64} {s : SegMem GPow}

/-- **Iteration `j`'s cuts are well formed** at `d` after a run from the entry: the frame from
its `FrameOk`, the round constants' pair from `Consts` and `RcAt`. -/
theorem wf_iter (Pr : Pre c mo tail b8 cap out x flags la hk ks) {lanes' : KeccakState}
    {d : MachineData} (M : MidL c la hk ks lanes' s d) {j : Nat} (hj : j < 12) {Ls : List Loc}
    {X : Cut2} (hrs : X.rs = [frameR, (18, 16)]) (hro : X.ro = [1]) :
    (X.env (gLoc Ls c.R (rcBase j) d) d 0).WFRo := by
  obtain ⟨σ1, h1, tb1, hk', -, -, -, hF, -⟩ := M.step
  have hRc : RcAt d.dmem := rcAt_of Pr M
  have hmem : ((ProverAsm.Statement.Keccak.rcLabel, 192) : Label × Nat) ∈
      WalkMem.keccakRoLabels :=
      WalkMem.mem_keccakRo_own (by simp [WalkMem.keccakOwnRoLabels])
  obtain ⟨hnw, -, hb⟩ := Pr.consts.2 _ hmem
  have hsub : 16 * j + 16 ≤ 192 := by omega
  obtain ⟨hnw1, e1⟩ := RowKit.nw_sub (o := 16 * j) (len := 16) hnw hsub (by decide)
  have hadd : ∀ t, rcBase j + BitVec.ofNat 64 t =
      ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 (16 * j + t) := fun t ↦ by
    rw [rcBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine wf_cut hrs hro ⟨hF.mapped, hF.noWrap⟩ (fun t ht ↦ ?_) hnw1 ?_
  · rw [hadd, hRc (16 * j + t) (by rw [WalkMem.rcBytes_length]; omega)]
    rfl
  · have hFnw : NoWrap (c.R - 8#64) 2808 := hF.noWrap
    refine ProverX64V3Clmul.Execute.SegWalk.apart_of_bytes (x := (c.R - 8#64, 2808))
      (b := (rcBase j, 16)) hFnw hnw1 (Nat.succ_pos _) (Nat.succ_pos _) fun p hpF hpB ↦ ?_
    obtain ⟨t, ht, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hpB
    rw [hadd] at hpF
    exact (hb (16 * j + t) (by omega)).2.1 (.inr hpF)


/-- **Iteration `j`'s cuts are within the run's bytes**: the frame, the round constants' pair to read. -/
theorem iter_in (hpl : KOn ρ k c la) {d : MachineData} {j : Nat} (hj : j < 12) {Ls : List Loc} {X : Cut2} (hrs : X.rs = [frameR, (18, 16)]) (hro : X.ro = [1])
    (r : Nat) (b : BitVec 64) (n : Nat) (hb : (X.env (gLoc Ls c.R (rcBase j) d) d 0).regions[r]? = some (b, n)) :
    ∀ i < n, ρ.Rd d.dmem (b + BitVec.ofNat 64 i) ∧
      (r ∉ (X.env (gLoc Ls c.R (rcBase j) d) d 0).roRegions → ρ.Wr d.dmem (b + BitVec.ofNat 64 i)) := by
  intro i hi
  have hlen : (X.env (gLoc Ls c.R (rcBase j) d) d 0).regions.length = 2 := by
    show (X.rs.map fun p ↦ (gLoc Ls c.R (rcBase j) d p.1, p.2)).length = 2
    rw [hrs]
    rfl
  have hr : r < 2 := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
  interval_cases r
  · rw [env_reg0 hrs] at hb
    cases hb
    exact (hpl.frame _ le_rfl i hi).imp_right fun h _ ↦ h
  · rw [env_reg1 hrs] at hb
    cases hb
    refine ⟨hpl.ro (ProverAsm.Statement.Keccak.rcLabel, 192) (WalkMem.mem_keccakRo_own (by simp [WalkMem.keccakOwnRoLabels])) _ _ ?_,
      fun h ↦ absurd (show (1 : Nat) ∈ X.ro by rw [hro]; exact List.mem_singleton_self _) h⟩
    rw [rcBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by omega)

/-- **One iteration** from the head after `j < 12` iterations: back at the head after `j + 1`, or,
after the twelfth, at the base (6260) with `keccakF1600` of the lanes at `848(%rsp)`. -/
theorem iter (hpl : KOn ρ k c la) (Pr : Pre c mo tail b8 cap out x flags la hk ks) {j : Nat}
    (hj : j < 12) {st0 : MachineState} (hpc : st0.pc = Host.addrOf (k + 5836))
    (Hd : Head c la hk ks lanes out w s j st0.data) :
    Eventually ρ.tr
      (fun st' ↦ (st'.pc = Host.addrOf (k + 5836) ∧ j + 1 < 12 ∧
          Head c la hk ks lanes out w s (j + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + 6260) ∧
          Rounds c la hk ks lanes out w s (keccakF1600 lanes) st'.data)) st0 := by
  have H : OpPre c := Pr.toOpPre
  have P : LanesPre c la hk ks := Pr.lanes
  have h8 : 8 ≤ c.R.toNat := by have := (Input.nums H).1; omega
  -- The first round (`wA`), from the head.
  have hwfA := wf_iter (Ls := headLocs) Pr Hd.toMidL hj (X := cH) rfl rfl
  have hmA : Match (cH.env (gLoc headLocs c.R (rcBase j) st0.data) st0.data 0) cH.S st0.data :=
    match_cut rfl gOk_head rfl rfl rfl rfl rfl (fun w hw ↦ by cases hw) Hd.rsp Hd.ctr
  have hRc0 : RcAt st0.data.dmem := rcAt_of Pr Hd.toMidL
  obtain ⟨hwA, hrspA, hr15A, hholdA, hdupA⟩ := a_leaf
  refine hpl.walk_then a_eq hwfA (iter_in hpl hj rfl rfl) ⟨trivial, trivial⟩ hpc hmA
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have e0A := env_reg0 (Ls := headLocs) (R := c.R) (rcb := rcBase j) (d := st0.data) (ret := 0)
    (X := cH) rfl
  have hatH := Hd.lanesAt.atoms (X := cH) (ret := 0) (rcb := rcBase j) rfl gOk_head headL_mem
    headP_mem
  have hval1 := round_val (rc_eval (X := cH) (t := 0) rfl hRc0 (by omega)) hatH.1 hatH.2
  have hA1 := At.of_leaf hm1 e0A frame_midL frame_midP hholdA hval1
  have hk1 := hm1.kept_ro hwfA
  have hs1 : SameOutside st0.data.dmem st1.data.dmem (FrOff c (limA.map (·.2))) :=
    (hm1.sameOutside_within hwfA hwA).mono fun a ha ↦ frame_writes e0A h8 limA_zero ha
  have hrsp1 : rspOf st1.data = c.R := (hm1.regs .rsp _ hrspA).trans (rsp_eval e0A)
  have hdf1 : st1.data.df = false := hm1.df.trans Hd.df
  have hr151 : reg st1.data .r15 = reg st0.data .r15 := hm1.regs .r15 _ hr15A
  have R1 : Rounds c la hk ks lanes out w s lanes st1.data :=
    Hd.toRounds.of_frame H P fwOk_limA kept_limA hk1 hs1 hrsp1 hdf1 hr151
      (LanesW.of_frame H hs1 lanes_limA Hd.lanesW)
  have hctr1 : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 48) 8 (8 + 16 * j) :=
    word_of_frame H hs1 (by decide) (by decide) ctr_limA Hd.ctr
  -- The second round (`wB`), from the middle.
  have hwfB := wf_iter (Ls := midLocs) Pr R1.toMidL hj (X := cM) rfl rfl
  have hmB : Match (cM.env (gLoc midLocs c.R (rcBase j) st1.data) st1.data 0) cM.S st1.data := by
    refine match_cut rfl gOk_mid rfl rfl rfl rfl rfl (fun w hw ↦ ?_) hrsp1 hctr1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hmem, ho⟩ := midDup_mem p hp
    exact ⟨rfl, rfl, p.1, p.2.1, p.2.2, rfl, rfl, hmem,
      dup_word hm1 e0A ho (List.all_eq_true.1 hdupA p hp)⟩
  have hRc1 : RcAt st1.data.dmem := rcAt_of Pr R1.toMidL
  have e0B := env_reg0 (Ls := midLocs) (R := c.R) (rcb := rcBase j) (d := st1.data) (ret := 0)
    (X := cM) rfl
  have hatM := hA1.atoms (X := cM) (ret := 0) (rcb := rcBase j) rfl gOk_mid midL_mem midP_mem
  have hval2' := round_val (rc_eval (X := cM) (t := 1) rfl hRc1 (by omega)) hatM.1 hatM.2
  have hval2 : ∀ i (h : i < 25), (roundNF 8 midL midP)[i].eval
      (cM.env (gLoc midLocs c.R (rcBase j) st1.data) st1.data 0) =
      (st lanes (j + 1))[i].toBitVec := fun i h ↦ by
    rw [st_succ lanes hj]
    exact hval2' i h
  have hload : (cM.env (gLoc midLocs c.R (rcBase j) st1.data) st1.data 0).load 0 56 8 =
      BitVec.ofNat 64 (8 + 16 * j) :=
    ProverX64V3Clmul.Execute.LoopEnv.load_of_wordAt (Env.base_eq e0B)
      (ProverX64V3Clmul.Execute.SegWalk.FrameAddress.frameW hctr1)
  obtain ⟨hwB, hrspB, hr15B, hholdB, hctrB⟩ := b_back
  obtain ⟨hwX, hrspX, hr15X, hholdX⟩ := b_exit
  refine hpl.walk_then b_eq hwfB (iter_in hpl hj rfl rfl) ⟨trivial, trivial, trivial⟩ hpc1 hmB
    ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
  · -- Back to the head: `j + 1 < 12`.
    have hc : backC.eval (cM.env (gLoc midLocs c.R (rcBase j) st1.data) st1.data 0) = true :=
      hc2.1
    rw [backC_eval hj hload] at hc
    have hj' : j + 1 < 12 := by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
      omega
    have hk2 := hm2.kept_ro hwfB
    have hs2 : SameOutside st1.data.dmem st2.data.dmem (FrOff c (limL.map (·.2))) :=
      (hm2.sameOutside_within hwfB hwB).mono fun a ha ↦ frame_writes e0B h8 limL_zero ha
    have hrsp2 : rspOf st2.data = c.R := (hm2.regs .rsp _ hrspB).trans (rsp_eval e0B)
    have hctr2 := slot_word hm2 e0B (o := 48) (by decide) hctrB
    rw [ctrS_eval hload, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ctr_lt hj),
      show 24 + 16 * j = 8 + 16 * (j + 1) by omega] at hctr2
    exact .done _ (.inl ⟨hpc2, hj',
      { toRounds := R1.of_frame H P fwOk_limL kept_limL hk2 hs2 hrsp2 (hm2.df.trans hdf1)
          (hm2.regs .r15 _ hr15B) (LanesW.of_frame H hs2 lanes_limL R1.lanesW)
        ctr := hctr2
        lanesAt := At.of_leaf hm2 e0B frame_headL frame_headP hholdB hval2 }⟩)
  · -- Out to the base: the twelfth iteration.
    have hc : backC.eval (cM.env (gLoc midLocs c.R (rcBase j) st1.data) st1.data 0) = false :=
      hc2.1
    rw [backC_eval hj hload] at hc
    have hj' : j = 11 := by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
      omega
    subst hj'
    have hk2 := hm2.kept_ro hwfB
    have hs2 : SameOutside st1.data.dmem st2.data.dmem (FrOff c (limX.map (·.2))) :=
      (hm2.sameOutside_within hwfB hwX).mono fun a ha ↦ frame_writes e0B h8 limX_zero ha
    have hrsp2 : rspOf st2.data = c.R := (hm2.regs .rsp _ hrspX).trans (rsp_eval e0B)
    have hlw : LanesW c st2.data.dmem (st lanes 12) := lanesW_of_leaf hm2 e0B hholdX hval2
    rw [st_twelve] at hlw
    exact .done _ (.inr ⟨hpc2, R1.of_frame H P fwOk_limX kept_limX hk2 hs2 hrsp2
      (hm2.df.trans hdf1) (hm2.regs .r15 _ hr15X) hlw⟩)

/-- **The prologue** (5769 to the head): `Head 0`. -/
theorem prologue (hpl : KOn ρ k c la) (Pr : Pre c mo tail b8 cap out x flags la hk ks)
    {m : MachineData} (R : Rounds c la hk ks lanes out w s lanes m) :
    Eventually ρ.tr
      (fun st ↦ st.pc = Host.addrOf (k + 5836) ∧ Head c la hk ks lanes out w s 0 st.data)
      ⟨m, Host.addrOf (k + 5769)⟩ := by
  have H : OpPre c := Pr.toOpPre
  have P : LanesPre c la hk ks := Pr.lanes
  have h8 : 8 ≤ c.R.toNat := by have := (Input.nums H).1; omega
  obtain ⟨σ1, h1, tb1, hk', -, -, -, hF, -⟩ := R.step
  have hwf : (cP.env (Input.gI c.R 0 0) m 0).WFRo := Input.wf_frame rfl ⟨hF.mapped, hF.noWrap⟩
  have hm : Match (cP.env (Input.gI c.R 0 0) m 0) cP.S m :=
    Input.match_frame rfl rfl rfl rfl rfl rfl rfl R.rsp
  have e0 : (cP.env (Input.gI c.R 0 0) m 0).regions[0]? = some (c.R - 8#64, 2808) :=
    Input.reg0 (X := cP) rfl
  obtain ⟨hw, hrsp, hr15, hhold, hctr⟩ := p_leaf
  refine hpl.walk_then p_eq hwf (env_in fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hpl.frame _ le_rfl) ⟨trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hval : ∀ i (h : i < 25),
      (atomsOf lanesL)[i].eval (cP.env (Input.gI c.R 0 0) m 0) = lanes[i].toBitVec := fun i h ↦ by
    have := Input.frame_load (X := cP) (la := 0) (elA := 0) (d := m) (ret := 0) rfl (R.lanesW i h)
    simpa [atomsOf, lanesL, NF.eval, Loc.atom, ofNat_toNat_u64, Sym.eval] using this
  have hk1 := hm1.kept_ro hwf
  have hs1 : SameOutside m.dmem st1.data.dmem (FrOff c (limL.map (·.2))) :=
    (hm1.sameOutside_within hwf hw).mono fun a ha ↦ frame_writes e0 h8 limL_zero ha
  have hrsp1 : rspOf st1.data = c.R := (hm1.regs .rsp _ hrsp).trans (Input.rsp_eval (X := cP) rfl)
  have hctr1 := slot_word hm1 e0 (o := 48) (by decide) hctr
  exact .done _ ⟨hpc1,
    { toRounds := R.of_frame H P fwOk_limL kept_limL hk1 hs1 hrsp1 (hm1.df.trans R.df)
        (hm1.regs .r15 _ hr15) (LanesW.of_frame H hs1 lanes_limL R.lanesW)
      ctr := hctr1
      lanesAt := by rw [st_zero]; exact At.of_leaf hm1 e0 frame_headL frame_headP hhold hval }⟩

/-- **The iterations** from the head after `j` of them, `11 - j` more after the next. -/
theorem loop (hpl : KOn ρ k c la) (Pr : Pre c mo tail b8 cap out x flags la hk ks) :
    ∀ n j, j + n = 11 → ∀ st0 : MachineState, st0.pc = Host.addrOf (k + 5836) →
      Head c la hk ks lanes out w s j st0.data →
      Eventually ρ.tr (fun st ↦ st.pc = Host.addrOf (k + 6260) ∧
        Rounds c la hk ks lanes out w s (keccakF1600 lanes) st.data) st0 := by
  intro n
  induction n with
  | zero =>
    intro j hj st0 hpc Hd
    refine (iter hpl Pr (by omega) hpc Hd).monoR fun st h ↦ ?_
    rcases h with ⟨-, hj', -⟩ | h
    · omega
    · exact h
  | succ n ih =>
    intro j hj st0 hpc Hd
    refine (iter hpl Pr (by omega) hpc Hd).bindR fun st h ↦ ?_
    rcases h with ⟨hpc', -, Hd'⟩ | h
    · exact ih (j + 1) (by omega) st hpc' Hd'
    · exact .done _ h

/-- **`RoundsSpec`** (5769 to 6260): `keccak_f` of the lanes at `848(%rsp)`. -/
theorem rounds_spec (hpl : KOn ρ k c la) : RoundsSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s m Pr R
  exact (prologue hpl Pr R).bindR fun st ⟨hpc, Hd⟩ ↦ loop hpl Pr 11 0 rfl st hpc Hd

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.rounds_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds
