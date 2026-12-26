module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Ends
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Call
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Writes
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Call

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the walk's kit

The cells' walk runs in `RowKit`'s frame (`RC.At`), its cuts with `free`'s GOT slot as region 3
(`mkCutF`). Each cut's facts hold the placed write's state (`PAt`) with the temporary blocks so far,
its runtime's bytes the piece's entry's outer memory or unmapped then (`PC.St`):

- `gotF_facts`: a runtime function's GOT slot, as `RC.got_facts` `malloc`'s;
- `entryF_at`: the piece's entry at a cut `mkCutF i [] regs ws`;
- `fw_of_limB`, `ownW_of_lim`: a leaf's writes (`limB`) are the handler's own (`OwnW`);
- `gh_gCM`, `callRtM`: a call into the runtime from a cut with more regions, memory results.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- **The cells' walk's context**: the piece's (`RowKit.RC`: the handler's, its machine `s` and
entry `m`), `keccak_steps` (`la`, `hk`, `ks`), the lanes pushed, the placed byte `cc`, the base, the
row's words so far. -/
structure PC where
  r : RC
  la : BitVec 64
  hk : VecHdr
  ks : Array KeccakState
  lanes : KeccakState
  cc : Fin 8
  base : Nat
  w : List Nat × UInt64

/-- **The placed write's state at `d`**, the temporary blocks `T`: `PAt` on the piece's machine,
its runtime's bytes and `T`'s the piece's entry's outer memory or unmapped then. -/
def PC.St [Kraken.Labels] (q : PC) (T : List Region) (d : MachineData) : Prop :=
  ∃ σ1 h1 tb1 hk', PAt q.r.c q.la q.hk q.ks q.lanes σ1 h1 q.r.s tb1 hk' T d ∧
    (∀ p, σ1.own p → q.r.O p ∨ Unm q.r.m p) ∧
    ∀ b ∈ T, ∀ p, InRange b.1 b.2 p → q.r.O p ∨ Unm q.r.m p

/-- A range of `limB` in region `0`: the return slot or one of the handler's writes (`fwOffs`),
off the rows' tables (`R + 1152` to `R + 1312`, `R + 1424` to `R + 1456`), in the frame. -/
def fwOk (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 ≤ 2808) && decide (q.2.1 < q.2.2) &&
    (decide (q.2.2 ≤ 1160) || (decide (1320 ≤ q.2.1) && decide (q.2.2 ≤ 1432)) ||
      decide (1464 ≤ q.2.1)) &&
    ((decide (q.2.2 ≤ 8)) ||
      fwOffs.any fun w ↦ decide (w.1 + 8 ≤ q.2.1) && decide (q.2.2 ≤ w.1 + 8 + w.2))

theorem limB_ok : ∀ q ∈ limB, (q.1 = 0 ∧ fwOk q = true) ∨ q = (4, 0, 16) := by decide

theorem limF_sub : ∀ q ∈ limF, q ∈ limB := fun _ h ↦ List.mem_append_left _ h

end

public section

variable [Host] {k : Nat} {r : RC}

open RC

/-! ## A runtime function's GOT slot -/

/-- **A runtime function's GOT slot**: its word, data memory not wrapping, apart from the frame
and the segment, not the callees' outer memory (`got_facts` for any of them). -/
theorem gotF_facts (P : r.Loc) {l : Label} (hl : l ∈ runtimeSyms) :
    WordAt r.m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧
      NoWrap (gotAddr l) 8 ∧ Apart (r.c.R - 8#64) 2808 (gotAddr l) 8 ∧
      Apart r.c.sa 272 (gotAddr l) 8 ∧
      ∀ i < 8, ¬ r.O (gotAddr l + BitVec.ofNat 64 i) := by
  have hgs := P.on.rt.2.2.2.2.1
  obtain ⟨hw, hnw, hown⟩ := hgs.1 _ hl
  have H := P.on.held
  have hdisj := H.disj
  have apart_l : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → GotApart a n →
      Apart a n (gotAddr l) 8 := fun {a} {n} hnw' hn hg ↦
    apart_of_bytes (x := (a, n)) (b := (gotAddr l, 8)) hnw' hnw hn (Nat.succ_pos 7)
      fun p hp hq ↦ by
        obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_toNat hnw).1 hq).1
          ((inRange_toNat hnw).1 hq).2
        exact hg l hl i hi hp
  refine ⟨hw, hnw, apart_l P.fr.noWrap (by decide) P.fr.got,
    apart_l (hdisj.1 _ List.mem_cons_self) (by decide) (H.got _ List.mem_cons_self),
    fun i hi ho ↦ ?_⟩
  have greg : ∀ x ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh r.s.mem.g,
      ¬ InRange x.1 x.2 (gotAddr l + BitVec.ofNat 64 i) := fun x hx ↦
    H.got x hx l hl i hi
  rcases ho with (h | h | ⟨b, hb, hin⟩ | ⟨kc, hkc, -, hin⟩ | h | ⟨x, hx, b, hb, hin⟩) |
    ⟨b, hb, hin⟩
  · exact hown i hi h
  · refine P.on.rt.2.2.2.2.2 l hl i hi ?_
    have e : r.c.R - 8#64 - BitVec.ofNat 64 r.c.S = rspOf r.m - BitVec.ofNat 64 (r.c.S + 8) := by
      rw [P.mid.rsp, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
    have h' : InRange (r.c.R - 8#64 - BitVec.ofNat 64 r.c.S) r.c.S _ := h
    unfold scratchRet InRange at *
    rw [← e]
    omega
  · exact greg b (mem_segRegions hb) hin
  · have hj : kc / pageCells < r.c.n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
    have hpm : (r.c.pg (kc / pageCells), cellBytes * pageCells) ∈
        segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh r.s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
    exact greg _ hpm (inRange_of_off (hdisj.1 _ hpm) (o := cellBytes * (kc % pageCells))
      (k := cellBytes) (by
        have := Nat.mod_lt kc (show 0 < pageCells by decide)
        simp only [cellBytes] at *; omega) hin)
  · exact H.table.2.2.2.1 l hl i hi h
  · have hx' : r.tb = some x := hx
    exact hgs.2.1 b (SegHeld.table_live (hx' ▸ H) hb) l hl i hi hin
  · exact hgs.2.1 b (P.rows.live b hb).1 l hl i hi hin

omit [Host] in
theorem free_mem : "free" ∈ runtimeSyms := by simp [runtimeSyms]

/-- `free`'s and `malloc`'s GOT slots are apart. -/
theorem got_free_malloc (P : r.Loc) : Apart (gotAddr "malloc") 8 (gotAddr "free") 8 := by
  have hp := P.on.rt.2.2.2.2.1.2.2
  unfold runtimeSyms at hp
  exact (List.pairwise_cons.1 hp).1 "free" (by simp)

/-! ## The entry -/

/-- **A cut over the frame, the segment and the two GOT slots is well formed** where they are
mapped. -/
theorem wf_rsF (P : r.Loc) {B : Cut2} (hrs : B.rs = rs0 ++ [(28, 8)]) {g : Nat → BitVec 64}
    (hg : r.Gh g) (h28 : g 28 = gotAddr "free") {d : MachineData}
    (hmF : Mapped d.dmem (r.c.R - 8#64) 2808) (hmS : Mapped d.dmem r.c.sa 272)
    (hmG : Mapped d.dmem (gotAddr "malloc") 8) (hmG' : Mapped d.dmem (gotAddr "free") 8) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_gh (k := k) hrs hg (d := d)
  rw [List.map_singleton, h28] at hreg
  obtain ⟨-, hgnw, hFG, hSG, -⟩ := got_facts P
  obtain ⟨-, hfnw, hFf, hSf, -⟩ := gotF_facts P free_mem
  have hFS : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨hmF, P.fr.noWrap⟩, ⟨hmS, P.on.held.disj.1 _ List.mem_cons_self⟩, ⟨hmG, hgnw⟩,
      ⟨hmG', hfnw⟩, trivial⟩) ?_
  intro i j b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hi : i < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hj : j < 4 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases i <;> interval_cases j <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact hFS | exact hFS.symm | exact hFG | exact hFG.symm
    | exact hSG | exact hSG.symm | exact hFf | exact hFf.symm | exact hSf | exact hSf.symm
    | exact got_free_malloc P | exact (got_free_malloc P).symm

/-- **The piece's entry is at its entry cut** `mkCutF i [] regs ws`, the ghosts `r.gE x` with
`x 28` `free`'s GOT slot: from its registers `regs` and words `ws` at the entry, `2^60 - 1` at
`1808`, and its facts `Q`. -/
theorem entryF_at (P : r.Loc) {i : Nat} {regs : List (Reg64 × Sym)} {ws : List Write} {ret : Nat}
    (x : Nat → BitVec 64) (h28 : x 28 = gotAddr "free")
    (hregs : ∀ p ∈ regs, r.m.regs.get64 p.1 =
      p.2.eval ((mkCutF i [] regs ws (ret := ret)).envAt k (r.gE x) r.m))
    (hws : ∀ w ∈ ws, ∀ j < w.n,
      r.m.dmem.get? (((mkCutF i [] regs ws (ret := ret)).envAt k (r.gE x) r.m).base w.r +
        BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval ((mkCutF i [] regs ws (ret := ret)).envAt k (r.gE x) r.m)) j))
    (hcap : WordAt r.m.dmem (r.c.R + 1808#64) 8 (2 ^ 60 - 1))
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : Q (r.gE x) r.m) :
    r.At k (mkCutF i [] regs ws (ret := ret)) Q (r.gE x) ⟨r.m, Host.addrOf (k + i)⟩ := by
  set B := mkCutF i [] regs ws (ret := ret) with hB
  have hg := gE_gh P x
  have hfx : Fixed r.m 8 (r.gE x) := gE_fixed x
  have hrs : B.rs = rs0 ++ [(28, 8)] := rfl
  have g28 : r.gE x 28 = gotAddr "free" := by simp [RC.gE, h28]
  obtain ⟨b0, -, b2⟩ := base_gh (k := k) hrs hg (d := r.m)
  have hreg := regions_gh (k := k) hrs hg (d := r.m)
  have b3 : (B.envAt k (r.gE x) r.m).base 3 = gotAddr "free" :=
    Env.base_eq (show (B.envAt k (r.gE x) r.m).regions[3]? = some (gotAddr "free", 8) by
      rw [hreg]; simp [g28])
  obtain ⟨hfw, -, -, -, hfO⟩ := gotF_facts P free_mem
  refine ⟨rfl, hfx, wf_rsF P hrs hg g28 P.fr.mapped (P.on.held.mapped _ List.mem_cons_self)
    (got_facts P).1.1 hfw.1, ?_, fun _ h ↦ h, fun _ _ ↦ rfl, ?_, ?_, ⟨hg, P.mid.df, hQ⟩⟩
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [hB, mkCutF, mkCut, List.cons_append, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | hp | rfl
      · show rspOf r.m = (B.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
        rw [b0, P.mid.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · exact hregs p hp
      · exact (hfx.regs .r15).symm
    · simp only [hB, mkCutF, mkCut, List.mem_append, List.mem_cons] at hw
      rcases hw with hw | rfl | rfl | hw
      · exact baseWords_known P hrs hg w hw j hj
      · have hj' : j < 8 := hj
        show r.m.dmem.get? ((B.envAt k (r.gE x) r.m).base 3 + BitVec.ofNat 64 (0 + j)) =
          some (Sym.byteOf ((Sym.label "free").eval (B.envAt k (r.gE x) r.m)) j)
        rw [b3]
        exact known_of_wordAt (off := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hfw) rfl j hj'
      · have hj' : j < 8 := hj
        show r.m.dmem.get? ((B.envAt k (r.gE x) r.m).base 0 + BitVec.ofNat 64 (1816 + j)) =
          some (Sym.byteOf ((Sym.lit (2 ^ 60 - 1)).eval (B.envAt k (r.gE x) r.m)) j)
        rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hcap) rfl j hj'
      · exact hws w hw j hj
    · simp only [hB, mkCutF, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact b2
      · exact b3
  · intro j b n hr _
    have hr' : (B.envAt k (r.gE x) r.m).regions[j]? = some (b, n) := hr
    rw [hreg] at hr'
    have hj4 : j < 4 := by
      have := (List.getElem?_eq_some_iff.mp hr').1
      simpa using this
    interval_cases j <;>
      simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame P
    · exact out_seg P
    · exact (got_facts P).2.2.2.2
    · rw [g28]; exact hfO
  · intro j hj
    simp [hB, mkCutF, mkCut] at hj

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
