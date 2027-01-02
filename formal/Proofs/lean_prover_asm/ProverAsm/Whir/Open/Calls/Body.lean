module

public import ProverAsm.Whir.Open.Calls.Args
public import ProverAsm.Whir.Open.Calls.Mid
public import ProverAsm.Whir.Open.Calls.Disp
public import ProverAsm.Runtime.X64.BcmpDf
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# Steps of the opening's body with `IN_TASK` set or not

- `OpenEnv`: the entry of the opening, its image, its code in place, its stack. `OpenEnv.home`, `OpenEnv.args`, `OpenEnv.got`.
- `Clr`: a state with `IN_TASK` cleared. Between its set and its clear the cut's facts (`CallKept`) are those of this state. `kept_clr`, `kept_of_clr`: in and out.
- `open_walk`: a walk of the body from a template. At each leaf: the cut's facts, and what stays (`Same`), from a check of the ranges that the leaf's state writes.
- `clr_got`, `clr_own`, `clr_arg`: the regions of a template. `cmp_step`: a call of `bcmp`.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

@[expose] public section

/-- **The opening's run**: its entry state, the image, the thread's block, the code at `k`, and `openFrame + 8` bytes of stack at the least. -/
structure OpenEnv [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (k : Nat) : Prop where
  pre : OpenPre rt S σ T pool wp tb cell sc a m0
  img : OpenImage S σ T pool wp tb cell sc a m0
  tbs : sc.tbs 0 = tb
  placed : Placed code k
  stack : openFrame + 8 ≤ S

/-- **The state with `IN_TASK` cleared.** -/
def Clr [Kraken.Labels] (tb : BitVec 64) (m : MachineData) : MachineData := { m with dmem := m.dmem.insert (itAt tb) 0 }

/-- **What the cut keeps**, with `IN_TASK` set or not: `CallKept` for the cleared state, and `IN_TASK` is data memory. -/
structure Body [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (f : Nat) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own (Clr tb m)
  map : (m.dmem.get? (itAt tb)).isSome

/-- What a leaf may write: the frame below the saved registers, `IN_TASK`, and the blocks `wr`. -/
def LimOk [Kraken.Labels] (A : Cut2) (g : Nat → BitVec 64) (tb : BitVec 64) (wr : List (BitVec 64 × Nat)) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ openFrame) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ((b = itAt tb ∧ n = 1) ∨ ∃ b' ∈ wr, ∀ q, InRange b n q → InRange b'.1 b'.2 q))

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own wr : List (BitVec 64 × Nat)} {f f' : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {rs : List (BitVec 64 × Nat)} {q : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem OpenEnv.home (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) : Home rt S σ T pool wp tb cell sc taken a.ps m0 := home_of E.pre E.img E.tbs
theorem OpenEnv.args (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) : Args σ T pool wp tb cell sc taken a.ps m0 16 := args_of E.pre E.img
theorem OpenEnv.got (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) : ∀ i < 16, GotApart (off (off (rspOf m0) 8) i) 1 := args_got E.img

/-! ## `IN_TASK` -/

theorem clr_get (tb q : BitVec 64) (m : MachineData) : (Clr tb m).dmem.get? q = if q = itAt tb then some 0 else m.dmem.get? q := by
  show (m.dmem.insert (itAt tb) 0).get? q = _
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
  by_cases h : q = itAt tb
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; exact beq_self_eq_true _)]
  · rw [ite_eq_right h, ite_eq_right (by rw [beq_iff_eq]; exact fun e ↦ h e.symm)]

theorem clr_ne (h : q ≠ itAt tb) : (Clr tb m).dmem.get? q = m.dmem.get? q := by rw [clr_get, ite_eq_right h]

theorem kept_same (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hS : 48 ≤ S) {m' : MachineData} (h : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) (hsp : rspOf m' = rspOf m)
    (hdf : m'.df = m.df) (hq : ∀ q, m'.dmem.get? q = m.dmem.get? q) : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m' :=
  h.walk H hS (hsp.trans h.rsp) hdf (fun q hm ↦ by rw [hq q]; exact hm) (W := fun _ ↦ False) (fun q _ ↦ hq q) fun _ hx ↦ hx.elim

theorem task_zero (h : WordAt m.dmem (itAt tb) 1 0) : m.dmem.get? (itAt tb) = some 0 := by
  have := h.byte (i := 0) (by decide)
  rwa [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at this

/-- **With `IN_TASK` clear the two are one.** -/
theorem kept_clr (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hS : 48 ≤ S) (h : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) :
    Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m := by
  have h0 := task_zero h.inTask
  refine ⟨kept_same H hS h rfl rfl fun q ↦ ?_, by rw [h0]; rfl⟩
  rw [clr_get]
  by_cases hq : q = itAt tb
  · rw [ite_eq_left hq, hq, h0]
  · rw [ite_eq_right hq]

theorem kept_of_clr (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hS : 48 ≤ S) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) (h0 : m.dmem.get? (itAt tb) = some 0) :
    CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m := by
  refine kept_same H hS h.kept rfl rfl fun q ↦ ?_
  rw [clr_get]
  by_cases hq : q = itAt tb
  · rw [ite_eq_left hq, hq, h0]
  · rw [ite_eq_right hq]

/-! ## The regions of a template -/

theorem clr_back {r : BitVec 64 × Nat} (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) (hr : Seen S m0 16 (Clr tb m).dmem r) : Seen S m0 16 m.dmem r :=
  ⟨hr.pos, hr.noWrap, fun i hi ↦ by
    by_cases hq : r.1 + BitVec.ofNat 64 i = itAt tb
    · rw [hq]; exact h.map
    · rw [← clr_ne hq]; exact hr.map i hi, hr.stack, hr.args⟩

/-- A GOT slot of the runtime's, and its word. -/
theorem clr_got (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) {l : Label} (hl : l ∈ runtimeSyms) :
    Seen S m0 16 m.dmem (gotAddr l, 8) ∧ WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  refine ⟨clr_back h (got_seen E.home E.got h.kept hl), ((got_at h.kept).1 l hl).1.of_agree fun i hi ↦ (clr_ne fun e ↦ ?_).symm⟩
  exact E.img.inTaskGot l hl i hi (by rw [e]; exact inRange_self (by decide))

/-- A byte of a held block is not `IN_TASK`. -/
theorem own_task (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) : q ≠ itAt tb := by
  rintro rfl
  exact (h.kept.own_src hb hq).elim E.home.task_rt fun ⟨r, hr, hin⟩ ↦ E.home.task_blocks ⟨r, List.mem_cons_of_mem _ hr, hin⟩

/-- A part of a held block. -/
theorem clr_own (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) {b : BitVec 64 × Nat} (hb : b ∈ own) {o n : Nat} (hn : o + n ≤ b.2) (h0 : 0 < n) :
    Seen S m0 16 m.dmem (off b.1 o, n) := by
  have hb2 : 0 < b.2 := by omega
  have := (clr_back h (own_seen E.home E.args h.kept hb (Nat.le_refl _) hb2)).part hn h0
  exact this

omit [Host] in
theorem mapped_keep {b : BitVec 64} {n : Nat} {d : DataMem} (h : Mapped d b n) (hq : InRange b n q) : (d.get? q).isSome := by
  rw [← eq_add_off (a := b) (q := q)]
  exact h _ hq

/-- **The arguments stay**, with `IN_TASK` set or not. -/
theorem clr_keep (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) {r : BitVec 64 × Nat} (hr : r ∈ a.regions.tail) (hm : (m0.dmem.get? q).isSome)
    (hq : InRange r.1 r.2 q) : m.dmem.get? q = m0.dmem.get? q :=
  (clr_ne (arg_byte E.pre hr hq).2.2.2.2.1).symm.trans (arg_keep E.pre h.kept hr hm hq)

/-- A region of the arguments. -/
theorem clr_arg (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) {r : BitVec 64 × Nat} (hr : r ∈ a.regions.tail) (hp : 0 < r.2)
    (hm : Mapped m0.dmem r.1 r.2) : Seen S m0 16 m.dmem r := clr_back h (arg_seen E.pre E.img h.kept hr hp hm)

/-- `IN_TASK` itself. -/
theorem clr_task (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) : Seen S m0 16 m.dmem (itAt tb, 1) := by
  have ha := E.args
  refine ⟨Nat.one_pos, by have := (itAt tb).isLt; unfold NoWrap; simp only; omega, fun i hi ↦ ?_, fun q hq hs ↦ ?_, fun i hi hq ↦ ?_⟩
  · obtain rfl : i = 0 := by simp only at hi; omega
    rw [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _]
    exact h.map
  · rw [one_eq hq] at hs
    exact E.home.taskOff.1 hs
  · exact ha.task i hi (one_eq hq)

/-- `IN_TASK` and a GOT slot are apart. -/
theorem task_got (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) {l : Label} (hl : l ∈ runtimeSyms) : Apart (gotAddr l) 8 (itAt tb) 1 := by
  refine Fragment.apart_of_disjoint (by decide) (by decide) (clr_got E h hl).1.noWrap (clr_task E h).noWrap fun q hq hq' ↦ ?_
  rw [one_eq hq'] at hq
  exact E.img.inTaskGot l hl _ hq (by rw [eq_add_off]; exact inRange_self (by decide))

/-! ## Walks -/

/-- Fewer bytes of stack arguments. -/
theorem _root_.ProverAsm.Whir.Rec.Kit.Args.fewer {N n : Nat} (h : Args σ T pool wp tb cell sc taken a.ps m0 n) (hN : N ≤ n) : Args σ T pool wp tb cell sc taken a.ps m0 N :=
  ⟨by have := h.wrap; omega, fun i hi ↦ h.map i (by omega), fun i hi ↦ h.still i (by omega), fun i hi ↦ h.task i (by omega)⟩

/-- **The cut's facts at a leaf.** -/
theorem open_leaf (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {st' : MachineState} (h : Body rt S σ T pool wp tb cell sc a m0 openFrame σ' lines own st.data)
    (hwf : (A.envAt k g st.data).WFRo) {N : Nat} (h0 : (A.regions g)[0]? = some (frameReg m0 openFrame N)) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hwr : ∀ b ∈ wr, b ∈ own)
    {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = openFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) (hlim : LimOk A g tb wr lim) :
    Body rt S σ T pool wp tb cell sc a m0 f' σ' lines own st'.data ∧ Same m0 a.ps (frOf lim) (own.filter (· ∉ wr)) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have H := E.home
  have hA := E.args
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  have h1 := H.rsp
  have h2 : (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat = (rspOf m0).toNat - (openFrame + 8) := H.sub hS
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ ∃ p ∈ lim, ∃ b n, (A.regions g)[p.1]? = some (b, n) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2 := hl.1.sameOutside_within hwf hw
  have hk : Kept st.data.dmem st'.data.dmem := hl.1.kept_ro hwf
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h3 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h4 : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (openFrame + 8) := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [h0]
      rfl
    rw [h3, h4, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  have inr : ∀ {p : Nat × Nat × Nat} {b n q}, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n → b.toNat + p.2.1 ≤ q.toNat → q.toNat < b.toNat + p.2.2 → InRange b n q := fun hb h6 h3 h4 ↦
    (inRange_iff (hwf.noWrap _ _ _ hb)).mpr (by omega)
  refine ⟨⟨h.kept.walk H (by omega) hrsp hl.1.df (fun q hm ↦ ?_) (W := fun q ↦ Mine S a.ps own m0 q) (fun q hq ↦ ?_) fun _ h ↦ h, hk _ h.map⟩, ⟨fun i hi hr ↦ hs _ fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_,
    fun b0 hb0 q hq ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_, fun q hq ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_⟩, fun q hq hr ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_⟩
  · rw [clr_get] at hm ⊢
    by_cases hq : q = itAt tb
    · rw [ite_eq_left hq]; rfl
    · rw [ite_eq_right hq] at hm ⊢
      exact hk q hm
  · rw [clr_get, clr_get]
    by_cases hx : q = itAt tb
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
      refine hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ hq ?_
      rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have h3 : (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.1 ≤ q.toNat := h3
        have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.2 := h4
        refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
        have := (H.pushes (by omega)).mp hx
        omega
      · obtain ⟨h6, h7⟩ := h5 b n hb
        have hq := inr hb h6 h3 h4
        rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
        · exact absurd (one_eq hq) hx
        · exact .inr (.inr ⟨b', hwr b' hb', h7 q hq⟩)
  · have hn := H.slot_nat hA.wrap (F := openFrame) (by omega) (show i < openFrame + 8 + 16 from hi)
    have hst := slot_cases H hA (F := openFrame) (by omega) (show i < openFrame + 8 + 16 from hi)
    rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h3 : (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.1 ≤ (slot m0 openFrame i).toNat := h3
      have h4 : (slot m0 openFrame i).toNat < (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.2 := h4
      have := hr (p.2.1 - 8, p.2.2 - 8) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp0]⟩, rfl⟩)
      simp only at this
      omega
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hq := inr hb h6 h3 h4
      rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
      · exact hst.2.1 (one_eq hq)
      · exact (h.kept.own_src (hwr b' hb') (h7 _ hq)).elim hst.1.1 fun ⟨r, hr', hin⟩ ↦ hst.1.2.2 ⟨r, List.mem_cons_of_mem _ hr', hin⟩
  · obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb0
    have hns := h.kept.own_stk H hb1 hq
    rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h3 : (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.1 ≤ q.toNat := h3
      have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.2 := h4
      exact hns (H.stkR.mpr (by omega))
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hq' := inr hb h6 h3 h4
      rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
      · exact own_task E h hb1 hq (one_eq hq')
      · exact of_decide_eq_true hb2 (own_eq h.kept hb1 (hwr b' hb') hq (h7 q hq') ▸ hb')
  · rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h3 : (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.1 ≤ q.toNat := h3
      have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.2 := h4
      exact H.stk_blocks (H.stkR.mpr (by omega)) ⟨_, List.mem_cons_self, hq⟩
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hq' := inr hb h6 h3 h4
      rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
      · rw [one_eq hq'] at hq
        exact H.task_blocks ⟨_, List.mem_cons_self, hq⟩
      · exact h.kept.own_ps H (hwr b' hb') (h7 q hq') hq
  · by_cases hp0 : p.1 = 0
    · rcases hlim p hp with ⟨-, h5⟩ | ⟨h5, -⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have h3 : (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.1 ≤ q.toNat := h3
        have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (openFrame + 8)).toNat + p.2.2 := h4
        exact hq (H.stkR.mpr (by omega))
      · exact h5 hp0
    · rcases hlim p hp with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact hp0 h5
      · exact hr p hp hp0 b n hb (inr hb (h5 b n hb).1 h3 h4)

/-- **A walk of the body** from a template with the frame and the regions `rs`, with vector registers and bounds; `wr` are the blocks that it writes. -/
theorem open_walk_all {N : Nat} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 openFrame σ' lines own st.data) (wr : List (BitVec 64 × Nat)) (hwr : ∀ b ∈ wr, b ∈ own)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hbd : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2) (hrs : A.regions g = frameReg m0 openFrame N :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 N st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → LimOk A g tb wr lim →
        Body rt S σ T pool wp tb cell sc a m0 f' σ' lines own st'.data ∧ Same m0 a.ps (frOf lim) (own.filter (· ∉ wr)) st.data.dmem st'.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') lv) (hN : N ≤ 16 := by decide) : Eventually (step1 Host.exe) R st := by
  have hA : Args σ T pool wp tb cell sc taken a.ps m0 N := E.args.fewer hN
  have hfm : Mapped st.data.dmem (frameReg m0 openFrame N).1 (frameReg m0 openFrame N).2 := fun i hi ↦ by
    have := frameReg_map E.home hA h.kept E.stack i hi
    by_cases hq : (frameReg m0 openFrame N).1 + BitVec.ofNat 64 i = itAt tb
    · rw [hq]; exact h.map
    · rwa [clr_ne hq] at this
  refine walk_all (F := openFrame) (n := N) E.home hA E.stack hfm E.placed hw hv hbd hrs hr hp hpc hregs hwords hlab hal hret hs
    (allOf_of_forall fun lf hlf st' hl hr' ↦ mem_of_allOf cont hlf st' hl hr' fun lim hsp ho hwn hlim ↦ ?_)
  exact open_leaf E h (tmpl_wf E.home hA E.stack hfm hrs hr hp) (by rw [hrs]; rfl) hl hwr hsp ho hwn hlim

/-- `open_walk_all` for a template with neither. -/
theorem open_walk (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 openFrame σ' lines own st.data) (wr : List (BitVec 64 × Nat)) (hwr : ∀ b ∈ wr, b ∈ own)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : A.vregs = []) (hbd : A.bounds = []) (hrs : A.regions g = frameReg m0 openFrame 16 :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 16 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → LimOk A g tb wr lim →
        Body rt S σ T pool wp tb cell sc a m0 f' σ' lines own st'.data ∧ Same m0 a.ps (frOf lim) (own.filter (· ∉ wr)) st.data.dmem st'.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  open_walk_all E h wr hwr hw (fun _ hp ↦ by rw [hv] at hp; cases hp) (fun _ hp ↦ by rw [hbd] at hp; cases hp) hrs hr hp hpc hregs hwords hlab hal hret hs cont

/-! ## `bcmp` -/

/-- **A call of `bcmp`** of `N` bytes. -/
theorem cmp_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hcmp : BcmpSpecDf Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : Body rt S σ T pool wp tb cell sc a m0 (openFrame + 8) σ' lines own st.data)
    (hpc : st.pc = Kraken.label! "bcmp") {x y : BitVec 64} {N : Nat} (hx : reg st.data .rdi = x) (hy : reg st.data .rsi = y) (hn : (reg st.data .rdx).toNat = N)
    (mx : Mapped st.data.dmem x N) (my : Mapped st.data.dmem y N) (wx : NoWrap x N) (wy : NoWrap y N) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ ((reg st'.data .rax).setWidth 32 = 0 ↔ bytesOf st.data.dmem x N = bytesOf st.data.dmem y N) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Body rt S σ T pool wp tb cell sc a m0 openFrame σ' lines own st'.data ∧ Same m0 a.ps [] own st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have H := E.home
  have h1 := H.rsp
  have hF : openFrame = 18056 := rfl
  have hpre := h.kept.rtPre H (Sr := Sr) (by omega) hSr
  have hrule : CallRule (Clr tb st.data) := h.kept.rule H (by decide) (by omega)
  have hst : StackOk st.data Sr := by
    obtain ⟨b1, b2, b3⟩ := hpre.1
    refine ⟨b1, b2, fun i hi ↦ ?_⟩
    have := b3 i hi
    by_cases hq : rspOf st.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i = itAt tb
    · rw [hq]; exact h.map
    · rw [← clr_ne hq]; exact this
  refine (hcmp.call (post := fun st' ↦ RetOf (fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false) st.data st') hpc ⟨hst, by rw [hx, hn]; exact mx, by rw [hy, hn]; exact my, by rw [hx, hn]; exact wx, by rw [hy, hn]; exact wy⟩
    hrule fun _ h ↦ h).mono fun st' ⟨p1, p2, ⟨p3, p4, p5⟩, p6⟩ ↦ ?_
  have sc' : ∀ q, scratch st.data Sr q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - openFrame := fun q hq ↦ by
    have := (h.kept.callee_stk H hSr).mp hq
    omega
  have stk : ∀ q, scratch st.data Sr q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := sc' q hq; omega)
  rw [hx, hy, hn] at p3
  have hkm : Kept st.data.dmem st'.data.dmem := p5.2
  refine ⟨p1, p3, p5.1, ⟨h.kept.walk H (by omega) ?_ (p6.trans h.kept.df.symm) (fun q hm ↦ ?_) (W := scratch st.data Sr) (fun q hq ↦ ?_) fun q hq ↦ ?_, hkm _ h.map⟩, ⟨fun i hi _ ↦ p4 _ fun hq ↦ ?_, fun b hb q hq ↦ p4 q fun hq' ↦ ?_,
    fun q hq ↦ p4 q fun hq' ↦ ?_⟩, fun q hq ↦ p4 q fun hq' ↦ hq (stk q hq')⟩
  · show rspOf st'.data = _
    rw [p2, show rspOf st.data = rspOf m0 - BitVec.ofNat 64 (openFrame + 8) from h.kept.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  · rw [clr_get] at hm ⊢
    by_cases hq : q = itAt tb
    · rw [ite_eq_left hq]; rfl
    · rw [ite_eq_right hq] at hm ⊢
      exact hkm q hm
  · rw [clr_get, clr_get]
    by_cases hx : q = itAt tb
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact p4 q hq
  · have := sc' q hq
    exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  · have := sc' _ hq
    have := H.slot_nat E.args.wrap (F := openFrame) (by omega) (show i < openFrame + 8 + 16 from hi)
    omega
  · exact h.kept.own_stk H hb hq (stk q hq')
  · exact H.stk_blocks (stk q hq') ⟨_, List.mem_cons_self, hq⟩

end

#guard_axioms open_walk
#guard_axioms cmp_step

end

end ProverAsm.Whir.Open
