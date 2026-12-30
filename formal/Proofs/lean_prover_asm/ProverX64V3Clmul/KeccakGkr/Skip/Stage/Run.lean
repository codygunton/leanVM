module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Glue
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Init
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R00
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R01
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R10
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R11
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R20
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R21
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R30
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R31
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R40
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.R41

/-!
# `SkipBlock::run` from `b51` to `b127` (x86-64)

The staging's 80 slice groups `g` (row `g / 16`, slice group `g % 16`), in order. The model's state
before slice group `g` is `pre g`, `SkipBlock::run`'s first `g` slice groups (`run_eq_pre`). At the
prologue of group `0` of slice group `g`, the box's sums are `pre g`'s (`At90`); `two_groups` runs
both of its `run_group`s to `b124` at `pre (g + 1)`'s, and a chain goes on to the next slice group's
prologue (`chain_next`) or, after the last, to `b127` (`chain_last`). `chain_init` is the first
chain, from `b51`. `stageSpec`: `StageSpec k`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Runtime (WordAt wordOf addrOf)
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- `SkipBlock::run`'s state before slice group `g`: the sums cleared, then the first `g` slice
groups. -/
def pre (sb : SkipBlock) (block : ℕ → BitVec 64) (g : ℕ) : SkipBlock :=
  (List.range g).foldl (fun s i ↦ SkipBlock.runSlices embedR block (i / 16) s (i % 16))
    { sb with acc := fun _ _ ↦ Ymm.zero }

/-- **At `b127`** with the sums `A`, memory kept as `StageSpec` says. -/
def Done127 [Host] (k : Nat) (m0 : MachineData) (F box : BitVec 64) (A : ℕ → ℕ → Ymm)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b127Offset) ∧ reg st.data .rsp = F ∧ reg st.data .r15 = box ∧
    AccW st.data.dmem box A ∧ KeptFrom F box m0 st.data

end

public section

/-! ## The model, slice group by slice group -/

theorem pre_succ (sb : SkipBlock) (block : ℕ → BitVec 64) (g : ℕ) :
    pre sb block (g + 1) = SkipBlock.runSlices embedR block (g / 16) (pre sb block g) (g % 16) := by
  simp only [pre, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A slice group: its packs staged, then its two groups. -/
theorem runSlices_eq (block : ℕ → BitVec 64) (M : SkipBlock) (r zs : ℕ) :
    SkipBlock.runSlices embedR block r M zs =
      ((({ M with packs := staged embedR block r zs } : SkipBlock).runGroup 0
        (wload M.weights r zs)).runGroup 1 (wload M.weights r zs)) := rfl

theorem pre_weights (sb : SkipBlock) (block : ℕ → BitVec 64) (g : ℕ) :
    (pre sb block g).weights = sb.weights := by
  induction g with
  | zero => rfl
  | succ g ih => rw [pre_succ, runSlices_eq]; exact ih

/-- **`SkipBlock::run` is its 80 slice groups.** -/
theorem run_eq_pre (sb : SkipBlock) (block : ℕ → BitVec 64) : sb.run embedR block = pre sb block 80 := by
  have hrow : ∀ r zs, zs ≤ 16 →
      (List.range zs).foldl (SkipBlock.runSlices embedR block r) (pre sb block (16 * r)) =
        pre sb block (16 * r + zs) := by
    intro r zs
    induction zs with
    | zero => intro _; simp
    | succ zs ih =>
      intro hzs
      have e := pre_succ sb block (16 * r + zs)
      rw [show (16 * r + zs) / 16 = r by omega, show (16 * r + zs) % 16 = zs by omega] at e
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, ← Nat.add_assoc, e]
  have hrun : ∀ r, (List.range r).foldl (SkipBlock.runRow embedR block)
      { sb with acc := fun _ _ ↦ Ymm.zero } = pre sb block (16 * r) := by
    intro r
    induction r with
    | zero => simp [pre]
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, SkipBlock.runRow,
        hrow r 16 le_rfl, show 16 * (r + 1) = 16 * r + 16 by ring]
  rw [SkipBlock.run, hrun 5]

/-! ## The decided chains -/

theorem groupOk_of {r : ℕ} (h0 : (List.range 8).all (fun i ↦ groupOk r (0 + i)) = true)
    (h1 : (List.range 8).all (fun i ↦ groupOk r (8 + i)) = true) : ∀ zs < 16, groupOk r zs = true := by
  intro zs hzs
  rcases (show zs < 8 ∨ 8 ≤ zs by omega) with h | h
  · have := List.all_eq_true.mp h0 zs (List.mem_range.mpr h)
    rwa [Nat.zero_add] at this
  · have := List.all_eq_true.mp h1 (zs - 8) (List.mem_range.mpr (by omega))
    rwa [show 8 + (zs - 8) = zs by omega] at this

/-- **Every slice group's chains check.** -/
theorem groupOk_all : ∀ r < 5, ∀ zs < 16, groupOk r zs = true := by
  intro r hr
  interval_cases r
  exacts [groupOk_of groupOk_00 groupOk_01, groupOk_of groupOk_10 groupOk_11,
    groupOk_of groupOk_20 groupOk_21, groupOk_of groupOk_30 groupOk_31, groupOk_of groupOk_40 groupOk_41]

theorem groupOk_mid {r zs : ℕ} (h : groupOk r zs = true) :
    check90 (T124 r zs 0) b124Offset [.at] r zs 1 = true := by
  simp only [groupOk, Bool.and_eq_true] at h
  exact h.1

theorem groupOk_next {r zs r' zs' : ℕ} (h : groupOk r zs = true) (hn : nextGroup r zs = some (r', zs')) :
    check90 (T124 r zs 1) b124Offset (.at :: groupPlan r' zs') r' zs' 0 = true := by
  simp only [groupOk, Bool.and_eq_true, hn] at h
  simpa [planAfter, hn] using h.2

theorem groupOk_last {r zs : ℕ} (h : groupOk r zs = true) (hn : nextGroup r zs = none) :
    check127 (T124 r zs 1) b124Offset [.at] = true := by
  simp only [groupOk, Bool.and_eq_true, hn] at h
  simpa [planAfter, hn] using h.2

theorem nextGroup_eq {g : ℕ} (hg : g + 1 < 80) :
    nextGroup (g / 16) (g % 16) = some ((g + 1) / 16, (g + 1) % 16) := by
  unfold nextGroup
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> omega
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> omega
  · omega

theorem nextGroup_bound {r zs r' zs' : ℕ} (hr : r < 5) (hzs : zs < 16)
    (hn : nextGroup r zs = some (r', zs')) : r' < 5 ∧ zs' < 16 := by
  unfold nextGroup at hn
  split_ifs at hn <;> cases hn <;> omega

/-! ## The chains -/

/-- A word of zero bytes. -/
theorem rd_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    rd d a = 0 := by
  have : wordOf d a 8 = 0 := by
    unfold wordOf
    rw [List.map_congr_left (g := fun _ ↦ 0) fun i hi ↦ by rw [h i (List.mem_range.mp hi)]; simp]
    simp
  rw [rd, this]
  rfl

/-- A slice group's plan: its embeddings' packs are the variables `staged` says. -/
theorem embV_plan {V : Nat → BitVec 64} {block : ℕ → BitVec 64} {r zs : ℕ} (hr5 : r < 5) (hzs : zs < 16)
    (hV : ∀ x < 5, ∀ q < 32, ∀ s < 4, V (packVar x q s) = staged embedR block r zs x q s) :
    EmbV V block (.at :: groupPlan r zs) := by
  intro s hs
  simp only [groupPlan, List.mem_cons, List.mem_map, List.mem_range] at hs
  rcases hs with rfl | rfl | ⟨kk, hk, rfl⟩
  · trivial
  · trivial
  · refine ⟨by unfold embPos; omega, by omega, by omega, fun q hq ↦ ?_⟩
    rw [hV _ (by omega) q hq _ (by omega)]
    show (embedR (words block (rowPositions r (4 * zs) (kk / 4) + kk % 4)) q).setWidth 64 =
      (embedR (words block (embPos r zs kk)) q).setWidth 64
    rw [show rowPositions r (4 * zs) (kk / 4) + kk % 4 = embPos r zs kk by
      unfold rowPositions embPos; omega]

theorem embV_at {V : Nat → BitVec 64} {block : ℕ → BitVec 64} : EmbV V block [.at] := by
  intro s hs
  rw [List.mem_singleton] at hs
  subst hs
  trivial

section
variable [Host] {k : Nat} {m0 : MachineData} {F box blk : BitVec 64} {wb : ℕ → BitVec 64}
  {sb : SkipBlock} {block : ℕ → BitVec 64}

/-- **A chain to `b90`**: from a template read off the machine, the prologue of group `half` of
`(r, zs)`, given what the chain's start read. -/
theorem chain_to90 (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {T : CutT} {i : Nat}
    {plan : List SStep} {r zs half : Nat} (hc : check90 T i plan r zs half = true) (hr5 : r < 5)
    (hzs : zs < 16) {pk : ℕ → ℕ → ℕ → BitVec 64} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + i)) (hrsp : reg st.data .rsp = F) (hr15 : reg st.data .r15 = box)
    (hkept : KeptFrom F box m0 st.data)
    (hA : AtCut slay T (Vread st.data.dmem (geoOf F box blk wb) pk) st.data)
    (hE : EmbV (Vread st.data.dmem (geoOf F box blk wb) pk) block plan) {A : ℕ → ℕ → Ymm}
    (hacc : ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4,
      Vread st.data.dmem (geoOf F box blk wb) pk (788 + (16 * p + 4 * kk + s)) = A p kk s)
    (hpk : ∀ x < 5, ∀ q < 32, ∀ s < 4, Vread st.data.dmem (geoOf F box blk wb) pk
      (if half == 0 then packVar x q s else 788 + packOff x q s / 8) = staged embedR block r zs x q s)
    (hstk : ∀ x < 5, ∀ kk < 3, ∀ j : Fin 4, Vread st.data.dmem (geoOf F box blk wb) pk
      (if half == 0 then wVar kk (posOf r zs x + j) else (wStackOff x kk + 8 * j) / 8) =
        wload sb.weights r zs x kk j) :
    Eventually (step1 Host.exe) (At90 k m0 F box sb.weights embedR block r zs half A) st := by
  refine (phase90 hp hc st hpc hA hE (blockAt_of hin hkept.1 pk)).mono
    fun st' ⟨hpc', Te, hend, hA', hk⟩ ↦ ?_
  have hsk := skept_slay (G := geoOf F box blk wb) hin.frN hin.frAl hrsp hr15 hA hA' hk hend.1
    fun w hw ↦ mem_need90 hend.2.2.2.2 (by
      rcases List.mem_append.mp hw with h | h
      exacts [.inr (.inl h), .inr (.inr (.inl h))])
  exact at90_of_end hend hA' hk hpc' hrsp hr15 hr5 hzs hacc hpk hstk
    (hkept.trans hsk hk.2.2.2.1 hk.2.2.2.2.2 hk.2.2.2.2.1)

/-- **The last chain**, to `b127`. -/
theorem chain_to127 (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {T : CutT} {i : Nat}
    {plan : List SStep} (hc : check127 T i plan = true) {pk : ℕ → ℕ → ℕ → BitVec 64}
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + i)) (hrsp : reg st.data .rsp = F)
    (hr15 : reg st.data .r15 = box) (hkept : KeptFrom F box m0 st.data)
    (hA : AtCut slay T (Vread st.data.dmem (geoOf F box blk wb) pk) st.data)
    (hE : EmbV (Vread st.data.dmem (geoOf F box blk wb) pk) block plan) {A : ℕ → ℕ → Ymm}
    (hacc : ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4,
      Vread st.data.dmem (geoOf F box blk wb) pk (788 + (16 * p + 4 * kk + s)) = A p kk s) :
    Eventually (step1 Host.exe) (Done127 k m0 F box A) st := by
  refine (phase127 hp hc st hpc hA hE (blockAt_of hin hkept.1 pk)).mono
    fun st' ⟨hpc', Te, hend, hA', hk⟩ ↦ ?_
  have hsk := skept_slay (G := geoOf F box blk wb) hin.frN hin.frAl hrsp hr15 hA hA' hk hend.1
    fun w hw ↦ mem_need127 hend.2 (by
      rcases List.mem_append.mp hw with h | h
      exacts [.inl h, .inr (.inl h)])
  obtain ⟨hrsp', hr15'⟩ := slay_at_regs hk.1
  refine ⟨hpc', hrsp'.trans hrsp, hr15'.trans hr15, ?_,
    hkept.trans hsk hk.2.2.2.1 hk.2.2.2.2.2 hk.2.2.2.2.1⟩
  have := accW_of hA' (fun w hw ↦ mem_need127 hend.2 (.inr (.inr hw))) hacc
  rwa [hr15'.trans hr15] at this

/-- The sums at `b124`, read off. -/
theorem acc_of124 {r zs half : Nat} {A : ℕ → ℕ → Ymm} {st : MachineState}
    (h : At124 k m0 F box sb.weights embedR block r zs half A st) (pk : ℕ → ℕ → ℕ → BitVec 64) :
    ∀ p < 130, ∀ kk < 4, ∀ s : Fin 4,
      Vread st.data.dmem (geoOf F box blk wb) pk (788 + (16 * p + 4 * kk + s)) = A p kk s := by
  intro p hp kk hkk s
  rw [Vread_box (by omega), show 8 * (16 * p + 4 * kk + s) = 128 * p + 32 * kk + 8 * s by omega]
  exact rd_of_wordAt (h.acc p hp kk hkk s)

/-- **From group `0` to group `1`** of slice group `(r, zs)`. -/
theorem chain_mid (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {r zs : Nat}
    (hr5 : r < 5) (hzs : zs < 16) {A : ℕ → ℕ → Ymm} (st : MachineState)
    (h : At124 k m0 F box sb.weights embedR block r zs 0 A st) :
    Eventually (step1 Host.exe) (At90 k m0 F box sb.weights embedR block r zs 1 A) st := by
  let pk : ℕ → ℕ → ℕ → BitVec 64 := fun _ _ _ ↦ 0
  refine chain_to90 hp hin (groupOk_mid (groupOk_all r hr5 zs hzs)) hr5 hzs (pk := pk) st h.pc h.rsp
    h.r15 h.kept (atCut_T124 hin hr5 hzs (by decide) h pk) embV_at (acc_of124 h pk)
    (fun x hx q hq s hs ↦ ?_) fun x hx kk hkk j ↦ ?_
  · show Vread _ _ pk (788 + packOff x q s / 8) = _
    rw [Vread_box (by unfold packOff; omega),
      show 8 * (packOff x q s / 8) = packOff x q s by unfold packOff; omega]
    exact rd_of_wordAt (h.packs x hx q hq s hs)
  · show Vread _ _ pk ((wStackOff x kk + 8 * j) / 8) = _
    have ho : wStackOff x kk % 8 = 0 ∧ wStackOff x kk + 32 ≤ 6304 :=
      (show ∀ x < 5, ∀ kk < 3, wStackOff x kk % 8 = 0 ∧ wStackOff x kk + 32 ≤ 6304 by decide) x hx kk hkk
    rw [Vread_frame (by omega), show 8 * ((wStackOff x kk + 8 * j) / 8) = wStackOff x kk + 8 * j by omega]
    exact rd_of_wordAt (h.stk x hx kk hkk j)

omit [Host] in
/-- A new slice group's packs and weights, read off. -/
theorem fresh_pk {d : DataMem} (pk : ℕ → ℕ → ℕ → BitVec 64) {r zs half : Nat} (hh : half = 0)
    (hV : ∀ x < 5, ∀ q < 32, ∀ s < 4, pk x q s = staged embedR block r zs x q s) :
    ∀ x < 5, ∀ q < 32, ∀ s < 4, Vread d (geoOf F box blk wb) pk
      (if half == 0 then packVar x q s else 788 + packOff x q s / 8) = staged embedR block r zs x q s := by
  intro x hx q hq s hs
  subst hh
  exact (Vread_pack hx hq hs).trans (hV x hx q hq s hs)

theorem fresh_stk (hin : StageIn m0 F box blk wb sb block) {d : DataMem} (hs : SKept F box m0.dmem d)
    (pk : ℕ → ℕ → ℕ → BitVec 64) {r zs half : Nat} (hr5 : r < 5) (hzs : zs < 16) (hh : half = 0) :
    ∀ x < 5, ∀ kk < 3, ∀ j : Fin 4, Vread d (geoOf F box blk wb) pk
      (if half == 0 then wVar kk (posOf r zs x + j) else (wStackOff x kk + 8 * j) / 8) =
        wload sb.weights r zs x kk j := by
  intro x hx kk hkk j
  subst hh
  show Vread d _ pk (wVar kk (posOf r zs x + j)) = _
  rw [Vread_weight hin hs pk hkk (by unfold posOf; omega)]
  rfl

/-- **From slice group `(r, zs)` to the next**, `(r', zs')`. -/
theorem chain_next (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {r zs r' zs' : Nat}
    (hr5 : r < 5) (hzs : zs < 16) (hn : nextGroup r zs = some (r', zs')) {A : ℕ → ℕ → Ymm}
    (st : MachineState) (h : At124 k m0 F box sb.weights embedR block r zs 1 A st) :
    Eventually (step1 Host.exe) (At90 k m0 F box sb.weights embedR block r' zs' 0 A) st := by
  obtain ⟨hr5', hzs'⟩ := nextGroup_bound hr5 hzs hn
  let pk := staged embedR block r' zs'
  exact chain_to90 hp hin (groupOk_next (groupOk_all r hr5 zs hzs) hn) hr5' hzs' (pk := pk) st h.pc
    h.rsp h.r15 h.kept (atCut_T124 hin hr5 hzs (by decide) h pk)
    (embV_plan hr5' hzs' fun x hx q hq s hs ↦ Vread_pack hx hq hs) (acc_of124 h pk)
    (fresh_pk pk rfl fun _ _ _ _ _ _ ↦ rfl) (fresh_stk hin h.kept.1 pk hr5' hzs' rfl)

/-- **After the last slice group**, `b127`. -/
theorem chain_last (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {r zs : Nat}
    (hr5 : r < 5) (hzs : zs < 16) (hn : nextGroup r zs = none) {A : ℕ → ℕ → Ymm} (st : MachineState)
    (h : At124 k m0 F box sb.weights embedR block r zs 1 A st) :
    Eventually (step1 Host.exe) (Done127 k m0 F box A) st :=
  chain_to127 hp hin (groupOk_last (groupOk_all r hr5 zs hzs) hn) (pk := fun _ _ _ ↦ 0) st h.pc h.rsp
    h.r15 h.kept (atCut_T124 hin hr5 hzs (by decide) h _) embV_at (acc_of124 h _)

/-- **The first chain**, from `b51` to the first slice group's prologue, the sums zero. -/
theorem chain_init (hp : Placed code k) {st : MachineState} (hin : StageIn st.data F box blk wb sb block)
    (hpc : st.pc = Host.addrOf (k + b51Offset)) :
    Eventually (step1 Host.exe) (At90 k st.data F box sb.weights embedR block 0 0 0
      (pre sb block 0).acc) st := by
  let pk := staged embedR block 0 0
  refine chain_to90 hp hin check90_init (by decide) (by decide) (pk := pk) st hpc hin.rsp hin.r15
    ⟨SKept.refl _ _ _, fun _ h ↦ h, rfl, hin.df⟩ (atCut_T51 hin pk)
    (embV_plan (by decide) (by decide) fun x hx q hq s hs ↦ Vread_pack hx hq hs)
    (fun p hp kk hkk s ↦ ?_) (fresh_pk pk rfl fun _ _ _ _ _ _ ↦ rfl)
    (fresh_stk hin (SKept.refl _ _ _) pk (by decide) (by decide) rfl)
  rw [Vread_box (by omega)]
  exact rd_zero fun i hi ↦ by rw [addr_add]; exact hin.acc0 _ (by omega)

/-- **Both groups of slice group `g`**: from the prologue of group `0` at `pre g`'s sums, `b124`
after group `1` at `pre (g + 1)`'s. -/
theorem two_groups (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) {g : Nat} (hg : g < 80)
    (st : MachineState) (h : At90 k m0 F box sb.weights embedR block (g / 16) (g % 16) 0 (pre sb block g).acc st) :
    Eventually (step1 Host.exe)
      (At124 k m0 F box sb.weights embedR block (g / 16) (g % 16) 1 (pre sb block (g + 1)).acc) st := by
  have hr5 : g / 16 < 5 := by omega
  have hzs : g % 16 < 16 := Nat.mod_lt _ (by decide)
  have hw := pre_weights sb block g
  rw [pre_succ]
  generalize pre sb block g = M at h hw ⊢
  rw [runSlices_eq, show wload M.weights = wload sb.weights by rw [hw]]
  refine (group_step hp hin (half := 0) (by decide) tendOk_all.1
    (Mdl := { M with packs := staged embedR block (g / 16) (g % 16) })
    (fun _ _ _ _ _ _ ↦ rfl) st h).bind fun st1 h1 ↦ ?_
  exact (chain_mid hp hin hr5 hzs st1 h1).bind fun st2 h2 ↦
    group_step hp hin (half := 1) (by decide) tendOk_all.2 (fun _ _ _ _ _ _ ↦ rfl) st2 h2

/-- **The slice groups from `g` on.** -/
theorem loop (hp : Placed code k) (hin : StageIn m0 F box blk wb sb block) :
    ∀ d g, g + d = 79 → ∀ st : MachineState,
      At90 k m0 F box sb.weights embedR block (g / 16) (g % 16) 0 (pre sb block g).acc st →
      Eventually (step1 Host.exe) (Done127 k m0 F box (pre sb block 80).acc) st := by
  intro d
  induction d with
  | zero =>
    intro g hg st h
    obtain rfl : g = 79 := by omega
    exact (two_groups hp hin (by decide) st h).bind fun st1 h1 ↦
      chain_last hp hin (by decide) (by decide) rfl st1 h1
  | succ d ih =>
    intro g hg st h
    refine (two_groups hp hin (by omega) st h).bind fun st1 h1 ↦ ?_
    exact (chain_next hp hin (by omega) (Nat.mod_lt _ (by decide)) (nextGroup_eq (by omega)) st1 h1).bind
      fun st2 h2 ↦ ih (g + 1) (by omega) st2 h2

/-- **`SkipBlock::run` from `b51` to `b127`.** -/
theorem stageSpec (hp : Placed code k) : StageSpec k := by
  intro st F box blk wb sb block hpc hin
  refine (chain_init hp hin hpc).bind fun st1 h1 ↦ (loop hp hin 79 0 rfl st1 h1).mono fun st' h ↦ .inr ?_
  obtain ⟨hpc', hrsp, hr15, hacc, hs, hkd, hrbp, hdf⟩ := h
  refine ⟨hpc', hrsp, hr15, hrbp, hdf, ?_, hkd, hs⟩
  rw [run_eq_pre]
  exact hacc

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
