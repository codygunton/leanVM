module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body.Walks
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put.Steps
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Bits
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Swap
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the loop's iteration: its piece

An iteration is a `put` piece (`PutKit`) whose context is the handler's at the loop's head
(`HCtx.at`). The code reads the hint's `digit_bits` there, so the piece re-opens the hint (region
2) as the handler's entry does, from the hint's facts at the head (`HintOk`), which a step of the
segment's machine keeps (`hintOk_at`).

- `hintOk_at`: `HintOk` at a later machine;
- `out_hintH`, `hint_sameH`, `hintF_leafH`: `FrameAddress.out_hint`, `ObsKit.hint_same`,
  `PutKit.hintF_leaf` from `HintOk` (not the handler's precondition);
- `DL`, `maskV`, `digitF`, `loopEx`: the loop's data, the digit's mask, the digits' words, the
  piece's own ghosts (50 to 59);
- `LoopAt`, `LGh`: the loop at the head, the loop's ghosts at a cut;
- `head_at`: the head's machine at the cut `hd` (`PutKit.start_at`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH apart_shrink not_out)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre Shape KeptG gE ExOk Stepped rs
  regions_rs base2 fresh3 frame_leaf)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

/-! ## The hint at a later machine -/

public section

variable [Host] {ρ : RunCfg} {c : HCtx} {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs}
  {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}

omit [Host] in
theorem apart_snd {a b : BitVec 64} {n k k' : Nat} (h : Apart a n b k) (hk : k' ≤ k) :
    Apart a n b k' := by
  unfold Apart at *; omega

/-- **The hint's facts at a later machine**: a step of the segment's machine keeps them. -/
theorem hintOk_at (H : HFrame c) (Hh : HintOk c)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb'
      c.m0 m) : HintOk (c.at σ' h' s' tb' m) := by
  have hpos : 0 < hintBytes := by decide
  have hown : ∀ p, InRange c.q hintBytes p → ¬ c.σ.own p :=
    fun p hp ↦ Hh.notOwned p ⟨_, List.mem_singleton_self _, hp⟩
  have hblk : ∀ p, InRange c.q hintBytes p → ¬ InRegions c.h.blocks p := fun p hp ⟨b, hb, hpb⟩ ↦
    not_inRange_of_apart' Hh.noWrap (H.on.held.disj.1 b (mem_segRegions hb))
      (Hh.seg b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))) hp hpb
  have hm := Hh.mapped
  exact
    { mapped := fun i hi ↦ hs.frame.kept_at (hm i hi) (hown _ (inRange_at _ hi)) (hblk _ (inRange_at _ hi))
      noWrap := Hh.noWrap
      notOwned := fun p ⟨r, hr, hp⟩ ho ↦ by
        rw [List.mem_singleton.1 hr] at hp
        rcases hs.frame.2.2.2.2.1 p ho with h1 | h1 | h1
        · exact hown p hp h1
        · exact not_isNone_of_isSome (mapped_byte hm hp) h1
        · exact hblk p hp h1
      frame := Hh.frame
      seg := fun r hr ↦ by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact Hh.seg _ List.mem_cons_self
        rcases List.mem_append.1 hr with hr | hb'
        · exact Hh.seg r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
        rcases hs.handed r hb' with hold | hd
        · exact Hh.seg r (List.mem_cons_of_mem _ (List.mem_append_right _ hold))
        · refine apart_of_bytes (x := (c.q, hintBytes)) Hh.noWrap hd.2.1 hpos (hs.held.pos r hb') fun p hpx hpr ↦ ?_
          rcases (handed_byte hd hpr).1 with h1 | h1 | h1
          · exact hown p hpx h1
          · exact not_isNone_of_isSome (mapped_byte hm hpx) h1
          · exact hblk p hpx h1
      table := OffTable.of_step hs Hh.noWrap hpos hm hown hblk Hh.table
      stack := Hh.stack }

/-- **The hint is not outer memory** (`FrameAddress.out_hint` from `HintOk`). -/
theorem out_hintH (H : HFrame c) (Hh : HintOk c) :
    ∀ i < hintBytes, ¬ Out c (c.q + BitVec.ofNat 64 i) := by
  have hown : ∀ i < hintBytes, ¬ c.σ.own (c.q + BitVec.ofNat 64 i) := fun i hi ho ↦
    Hh.notOwned _ ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho
  have hreg : ∀ r ∈ pageRegs c.pg c.n ++ c.h.blocks, Apart c.q hintBytes r.1 r.2 :=
    fun r hr ↦ Hh.seg r (List.mem_cons_of_mem _ hr)
  exact not_out H Hh.noWrap hown (apart_snd Hh.stack (Nat.le_add_right _ _)) hreg Hh.table

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx}

/-- **The hint's bytes at a cut** of a piece over `c` (`ObsKit.hint_same` from `HintOk`). -/
theorem hint_sameH (H : HFrame c) (Hh : HintOk c) {B : Cut2} {rest : List (Nat × Nat)}
    (hrs : B.rs = rs ++ rest)
    (hd : ∀ x ∈ B.dirty, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (h17 : g 17 = c.R - 8#64) (h20 : g 20 = c.sa)
    {i : Nat} (hi : i < hintBytes) :
    st.data.dmem.get? (c.q + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.q + BitVec.ofNat 64 i) := by
  refine hA.frame _ fun h ↦ ?_
  rcases h with ⟨⟨r, lo, hi'⟩, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [regions_rs (k := k) hrs] at hb
    dsimp only at h1 h2
    rcases hd _ hq with ⟨hr, hle⟩ | ⟨hr, hle⟩ <;> dsimp only at hr hle <;> subst hr
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h17] at h1 h2
      exact not_inRange_of_apart' Hh.noWrap H.frame.noWrap Hh.frame (inRange_off0 hi)
        (ObsKit.reg0_frame H hle h1 h2)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h20] at h1 h2
      have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      have hin : InRange c.sa segBytes (c.q + BitVec.ofNat 64 i) := by
        unfold NoWrap segBytes at hnwS
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold segBytes; omega)]
        unfold segBytes
        omega
      exact not_inRange_of_apart' Hh.noWrap hnwS (Hh.seg _ List.mem_cons_self) (inRange_off0 hi)
        hin
  · exact h
  · exact out_hintH H Hh i hi h
  · exact not_isNone_of_isSome (Hh.mapped i hi) h

variable {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat}

/-- **The hint re-opened** (`PutKit.hintF_leaf` from `HintOk`). -/
theorem hintF_leafH (H : LPre X fr os) (Hh : HintOk X.d) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {j n : Nat} (SB : Shape B [(j, n)] os) (hn : n ≤ hintBytes)
    (hBa : B.aliases = [(.var j, 2, 0)]) (hBb : B.born = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hσ : ∀ i, KeptG i → σ.lookup i = none)
    (hj : gOf σ (A.envAt k g st.data) j = X.d.q)
    (hok : edgeOk2 σ A B 2 S lim = true)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hP : PF X fr s' Q (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg : Gh X g := (hPF hA.p).1
  have hg' : Gh X (gOf σ (A.envAt k g st.data)) := hg.over H.ex hσ
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnwQ := Hh.noWrap
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B (gOf σ (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := j) (n := n) SB.rs hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ by rw [hBb] at h; cases h)
    all_goals rw [hj]
    · exact fun i hi ↦ hk0 _ (Hh.mapped i (by omega))
    · unfold NoWrap at hnwQ ⊢; omega
    · exact apart_shrink Hh.frame hn
    · exact apart_shrink (Hh.seg (X.d.sa, segBytes) List.mem_cons_self) hn
    · exact fun _ i hi ↦ out_hintH H.toHFrame Hh i (by omega)
  refine frame_leaf H hArs hArsp hA hPF hso hok hcov hlimF hg' hm hpc hfr ?_ (SB.bd H hg') hP
  intro q hq
  rw [hBa, List.mem_singleton] at hq
  subst hq
  show gOf σ (A.envAt k g st.data) j = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := j) (n := n) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

end

/-! ## The loop's data and ghosts -/

@[expose] public section

/-- **The digit loop's data**: `ndigits`, the bits' base, the first digit's bit `st`, the
logarithm `n`, `digit_bits`. -/
structure DL where
  nd : Nat
  bb : Nat
  st : Nat
  n : Nat
  db : Nat

/-- The digit's mask the code stores: `-1 << db`, `0` at `db = 64`. -/
def maskV (db : Nat) : Nat := if db = 64 then 0 else 2 ^ 64 - 2 ^ db

/-- The digits' words. -/
def digitF (D : DL) (j : Nat) : E := digit D.n D.st D.db j

/-- **The loop's ghosts**: `j`, `ndigits`, the bits' base, `st`, `n`'s lanes, the mask, the hint,
the reduction's constant `27` and `0`. -/
def loopEx (D : DL) (q : BitVec 64) (j : Nat) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 j), (51, BitVec.ofNat 64 D.nd), (52, BitVec.ofNat 64 D.bb),
    (53, BitVec.ofNat 64 D.st), (54, BitVec.ofNat 64 (D.n % 2 ^ 64)),
    (55, BitVec.ofNat 64 (D.n / 2 ^ 64)), (56, BitVec.ofNat 64 (maskV D.db)), (57, q),
    (58, BitVec.ofNat 64 27), (59, BitVec.ofNat 64 0)]

/-- **The loop at its head**, at the piece's entry `X.d.m0`: `j` in RBP, the loop's words in the
frame; `j < ndigits < 2^32`, the run below `MAX_CELLS`, `st < 2^32`, `n` a `u128`,
`digit_bits ≤ 64`; the hint's facts and `digit_bits` its `u32` at `16`; the piece's cell
`bb + j`, its word digit `j`, its own ghosts the loop's. -/
structure LoopAt [Kraken.Labels] (X : PCtx) (D : DL) (j : Nat) : Prop where
  rbp : reg X.d.m0 .rbp = BitVec.ofNat 64 j
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  ndW : WordAt X.d.m0.dmem (X.d.R + 504#64) 8 D.nd
  bbW : WordAt X.d.m0.dmem (X.d.R + 48#64) 8 D.bb
  stW : WordAt X.d.m0.dmem (X.d.R + 160#64) 8 D.st
  n0 : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 (D.n % 2 ^ 64)
  n1 : WordAt X.d.m0.dmem (X.d.R + 144#64) 8 (D.n / 2 ^ 64)
  maskW : WordAt X.d.m0.dmem (X.d.R + 784#64) 8 (maskV D.db)
  hintW : WordAt X.d.m0.dmem (X.d.R + 32#64) 8 X.d.q.toNat
  c27 : WordAt X.d.m0.dmem (X.d.R + 96#64) 8 27 ∧ WordAt X.d.m0.dmem (X.d.R + 104#64) 8 0
  dbW : WordAt X.d.m0.dmem (X.d.q + 16#64) 4 D.db
  hint : HintOk X.d
  df : X.d.m0.df = false
  jlt : j < D.nd
  nd32 : D.nd < 2 ^ 32
  bbLt : D.bb + D.nd ≤ maxCells
  st32 : D.st < 2 ^ 32
  nlt : D.n < 2 ^ 128
  dbLe : D.db ≤ 64
  t : X.t = D.bb + j
  v : X.v = digitF D j
  ex : X.ex = loopEx D X.d.q j

/-- **The loop's ghosts** among a cut's. -/
structure LGh (D : DL) (q : BitVec 64) (j : Nat) (g : Nat → BitVec 64) : Prop where
  j : g 50 = BitVec.ofNat 64 j
  nd : g 51 = BitVec.ofNat 64 D.nd
  bb : g 52 = BitVec.ofNat 64 D.bb
  st : g 53 = BitVec.ofNat 64 D.st
  n0 : g 54 = BitVec.ofNat 64 (D.n % 2 ^ 64)
  n1 : g 55 = BitVec.ofNat 64 (D.n / 2 ^ 64)
  mask : g 56 = BitVec.ofNat 64 (maskV D.db)
  q : g 57 = q
  c27 : g 58 = BitVec.ofNat 64 27
  c0 : g 59 = BitVec.ofNat 64 0

/-- At the head: the kit's facts on the entry's machine. -/
def PH [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X Put.fr X.d.s fun _ ↦ True

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {D : DL} {j : Nat}

omit [Host] in
theorem maskV_lt (db : Nat) : maskV db < 2 ^ 64 := by
  unfold maskV; split
  · decide
  · have := Nat.one_le_two_pow (n := db); omega

theorem LoopAt.exOk (L : LoopAt X D j) : ExOk X := by
  intro p hp
  rw [L.ex] at hp ⊢
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

/-- **The loop's ghosts**, from the kit's. -/
theorem LoopAt.lgh (L : LoopAt X D j) {g : Nat → BitVec 64} (hg : Gh X g) :
    LGh D X.d.q j g := by
  have e : ∀ p ∈ loopEx D X.d.q j, g p.1 = p.2 := fun p hp ↦ hg.ex p (by rw [L.ex]; exact hp)
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩

omit [Host] in
/-- The head is a `PutKit` start cut. -/
theorem hd_shape : PutKit.StartShape hd [(.rbp, 50)] fws :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The head's machine is at the cut `hd`** (`PutKit.start_at`). -/
theorem head_at (H : HFrame X.d) (L : LoopAt X D j) :
    At2 k X.d.m0 8 (Out X.d) NoH hd (PH X) (gE X) ⟨X.d.m0, Host.addrOf (k + 4016)⟩ := by
  have hg : Gh X (gE X) := PutKit.gE_gh H L.exOk
  have hl := L.lgh hg
  have hv : ∀ {o x : Nat} {j : Nat}, WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 o) 8 x →
      gE X j = BitVec.ofNat 64 x →
      WordAt X.d.m0.dmem (X.d.R + BitVec.ofNat 64 o) 8 (gE X j).toNat := fun hw e ↦ by
    rw [e, FrameAddress.toNat_ofNat_of_wordAt hw le_rfl]; exact hw
  exact PutKit.start_at H L.exOk hd_shape
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      exact L.rbp.trans hl.j.symm)
    (fun p hp ↦ by
      simp only [fws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv L.ndW hl.nd
      · exact hv L.bbW hl.bb
      · exact hv L.stW hl.st
      · exact hv L.n0 hl.n0
      · exact hv L.n1 hl.n1
      · exact hv L.maskW hl.mask
      · exact hv L.hintW (by rw [hl.q, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      · exact hv L.c27.1 hl.c27
      · exact hv L.c27.2 hl.c0)
    L.segW L.df

end


/-! ## A cut again at another machine of the same memory -/

@[expose] public section

/-- A word's value that reads only ghosts and regions' bases. -/
def pureSym : Sym → Bool
  | .lit _ => true
  | .var _ => true
  | .ptr _ _ => true
  | _ => false

/-- The ghosts of `g_pow`'s loop's state `pw`: the frame from `R - 8`, the lookup. -/
def gp [Kraken.Labels] (R : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then R - 8#64 else if j = 23 then addrOf FrameAddress.spillLabel else 0

end

public section

theorem pure_eval [Kraken.Labels] {s : Sym} (h : pureSym s = true) {e1 e2 : Env}
    (hv : e1.vars = e2.vars) (hr : e1.regions = e2.regions) : s.eval e1 = s.eval e2 := by
  cases s <;> simp_all [pureSym, Sym.eval, Env.base]

theorem wfro_congr {e1 e2 : Env} (h : e1.WFRo) (hr : e2.regions = e1.regions)
    (hm : e2.mem0 = e1.mem0) (hro : e2.roRegions = e1.roRegions) : e2.WFRo := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨by rw [hr]; exact a, by rw [hr, hm]; exact b, by rw [hr, hro]; exact c⟩

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **A cut at another machine of the same memory**: `B` is `A` at another directive with other
registers, `A` with no labels, aliases, vector registers or bounds and words of ghosts and
bases only; a machine with `st`'s memory and `B`'s registers is at `B`. -/
theorem retarget {m0 : MachineData} {fsz : Nat} {O : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz O Hh A P g st) {i' : Nat} {regs' : List (Reg64 × Sym)}
    (hB : B = { A with i := i', regs := regs' })
    (hlab : A.labels = []) (hal : A.aliases = []) (hvr : A.vregs = []) (hbd : A.bounds = [])
    (hpure : A.words.all (fun w ↦ pureSym w.v) = true)
    (hpc : st'.pc = Host.addrOf (k + i')) (hd : st'.data.dmem = st.data.dmem)
    (hr : ∀ p ∈ regs', st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g st'.data))
    (hP : P g st'.data) : At2 k m0 fsz O Hh B P g st' := by
  subst hB
  refine
    { pc := hpc
      fixed := hA.fixed
      wf := wfro_congr hA.wf rfl hd rfl
      m := Cut2.match_of hr (fun w hw i hi ↦ ?_)
        (fun p hp ↦ absurd (show p ∈ A.labels from hp) (by rw [hlab]; exact List.not_mem_nil))
        (fun p hp ↦ absurd (show p ∈ A.aliases from hp) (by rw [hal]; exact List.not_mem_nil))
        (fun p hp ↦ absurd (show p ∈ A.vregs from hp) (by rw [hvr]; exact List.not_mem_nil))
        (fun p hp ↦ absurd (show p ∈ A.bounds from hp) (by rw [hbd]; exact List.not_mem_nil))
      kept := by have := hA.kept; rw [← hd] at this; exact this
      frame := by have := hA.frame; rw [← hd] at this; exact this
      outer := hA.outer
      born := hA.born
      p := hP }
  have h1 := hA.m.known w hw i hi
  have h2 : w.v.eval (({ A with i := i', regs := regs' } : Cut2).envAt k g st'.data) =
      w.v.eval (A.envAt k g st.data) := pure_eval (List.all_eq_true.1 hpure w hw) rfl rfl
  show st'.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
    some (Sym.byteOf (w.v.eval (({ A with i := i', regs := regs' } : Cut2).envAt k g st'.data)) i)
  rw [h2, hd]
  exact h1

/-! ## `g_pow`'s loop's state -/

theorem pw_regions {R : BitVec 64} {d : MachineData} :
    (pw.envAt k (gp R) d).regions = [(R - 8#64, 2808), (addrOf FrameAddress.spillLabel, 16)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, pw, gp]

/-- **`g_pow`'s loop's state at a machine** with the memory of a piece's context `c`'s entry and
RSP `R`: the frame, the constant `27`, the lookup. -/
theorem pw_at {c : HCtx} (H : HFrame c)
    (h27 : WordAt c.m0.dmem (c.R + 96#64) 8 27 ∧ WordAt c.m0.dmem (c.R + 104#64) 8 0)
    {m : MachineData} (hd : m.dmem = c.m0.dmem) (hr : rspOf m = c.R) :
    (pw.envAt k (gp c.R) m).WFRo ∧ Match (pw.envAt k (gp c.R) m) pw.S m := by
  have hreg := pw_regions (k := k) (R := c.R) (d := m)
  have hl : FrameAddress.spillLabel ∈ lookupLabels := by
    simp [lookupLabels, FrameAddress.spillLabel]
  have hlk := H.on.consts.1 FrameAddress.spillLabel hl
  have b0 : (pw.envAt k (gp c.R) m).base 0 = c.R - 8#64 := by simp [Env.base, hreg]
  have b1 : (pw.envAt k (gp c.R) m).base 1 = addrOf FrameAddress.spillLabel := by
    simp [Env.base, hreg]
  have A01 := (H.frame.lookups FrameAddress.spillLabel hl _ List.mem_cons_self).symm
  have hM : ∀ b n, Mapped c.m0.dmem b n → Mapped (pw.envAt k (gp c.R) m).mem0 b n :=
    fun b n h ↦ by show Mapped m.dmem b n; rw [hd]; exact h
  refine ⟨Env.wf_of_ro (by
      rw [hreg]
      refine ⟨⟨hM _ _ H.frame.mapped, H.frame.noWrap⟩, ⟨hM _ _ fun i hi ↦ ?_, hlk.2.2.1⟩, trivial⟩
      have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
      rw [this]; rfl) ?_, ?_⟩
  · intro r r' b b' n n' hro hne h1 h2
    rw [hreg] at h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'2 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have e : (pw.envAt k (gp c.R) m).roRegions = [1] := rfl
    rw [e] at hro
    interval_cases r
    · interval_cases r'
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact A01
    · exact absurd (List.mem_singleton_self 1) hro
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
    · simp only [pw, List.mem_singleton] at hp
      subst hp
      show rspOf m = (pw.envAt k (gp c.R) m).base 0 + BitVec.ofInt 64 8
      rw [b0, hr]; exact (BitVec.sub_add_cancel _ _).symm
    · simp only [pw, List.mem_cons, List.not_mem_nil, or_false] at hw
      change m.dmem.get? ((pw.envAt k (gp c.R) m).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (pw.envAt k (gp c.R) m)) i)
      rw [hd]
      rcases hw with rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
      · rw [b0]; exact FrameAddress.known_of_wordAt (FrameAddress.frameW h27.1) rfl i hi
      · rw [b0]; exact FrameAddress.known_of_wordAt (FrameAddress.frameW h27.2) rfl i hi
      · rw [b1]
        show c.m0.dmem.get? (addrOf FrameAddress.spillLabel + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
        rw [hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
      · rw [b1]
        show c.m0.dmem.get? (addrOf FrameAddress.spillLabel + BitVec.ofNat 64 (8 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
        rw [hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
    · simp only [pw, List.mem_singleton] at hp
      subst hp
      exact b1
    · simp only [pw, List.mem_singleton] at hp
      subst hp
      show (BinOp.apply .and .W64 ((pw.envAt k (gp c.R) m).base 1 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [FrameAddress.z0, BitVec.add_zero, b1]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hlk.2.1
      omega

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body
