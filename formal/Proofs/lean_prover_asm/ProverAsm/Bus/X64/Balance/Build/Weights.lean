module

public import ProverAsm.Bus.X64.Balance.Build.Walks
public import ProverAsm.Bus.X64.Balance.Build.Values
public import ProverAsm.Bus.X64.Balance.LayoutsPre
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Bus.X64.Balance.Steps.Alloc
public import ProverAsm.Bus.X64.Balance.Steps.Scan
public import ProverAsm.Bus.X64.Balance.SamplesRun
public import ProverAsm.Bus.X64.Balance.Forms.StepM
public import ProverAsm.Bus.X64.Balance.Steps.First

/-!
# `prove_balance` from `β`'s draw to `count_weights`' block (776 to 781)

At `β`'s draw (`cB`, 776) part A's facts (`PSm`) become what every later cut carries (`BaseE`, `base776`): the
`FiatShamirState` (region 7) an entry region, `w`'s block (region 8) the one block. `count_weights` calls
`malloc(384)` (778, `step_cB`); a null block panics (779); else the block is region 7 of `c781`, the newest of the
blocks, and `F192::ONE`'s 16 bytes (`.Lanon...51`, a table of `balanceRodata`) region 8, an entry region
(`step_c779`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult and_self add_eq)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Transcript.X64Tier (LimbsAt)

@[expose] public section

/-- A byte in a block's range, the block one of `L`, is in a block of `L`. -/
theorem inBlk_of_range {L : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (hx : x ∈ L) (hnw : NoWrap x.1 x.2)
    {q : BitVec 64} (hq : InRange x.1 x.2 q) : InBlk L q := by
  unfold NoWrap at hnw
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
  exact ⟨x, hx, hq.1, hq.2⟩

theorem gC_hasG [Kraken.Labels] {A B : Cut2} {ex : List Nat} {vs : List (Nat × Sym)} {lf : Leaf}
    (h : hasG A B ex vs lf = true) {res : List (Reg64 × Nat)} {j : Nat}
    (hj : res.find? (fun q => q.2 == j) = none) (env : Env) (d : MachineData) {v : Sym} (hv : (j, v) ∈ vs) :
    gC (sigmaOf A B lf.S ex) res [] env d j = v.eval env := by
  have := List.all_eq_true.mp h _ hv
  simp only [beq_iff_eq] at this
  rw [gC_sv hj, this]

/-- **The tuples' and the layouts' blocks in `L`**: the tuples' 256 bytes at `t`, and for each side `l` with blocks
its layout's offsets, `8` bytes a block, at `b l`, their count `n l`. -/
def TL (a : BalanceArgs) (L : List (BitVec 64 × Nat)) (t : BitVec 64) (b n : Nat → BitVec 64) : Prop :=
  (t, 256) ∈ L ∧ ∀ l < 3, sideBs a l ≠ [] →
    (b l, 8 * (sideBs a l).length) ∈ L ∧ (n l).toNat = (sideBs a l).length

theorem TL.mono {a : BalanceArgs} {L L' : List (BitVec 64 × Nat)} {t : BitVec 64} {b n : Nat → BitVec 64}
    (h : TL a L t b n) (hL : ∀ x ∈ L, x ∈ L') : TL a L' t b n :=
  ⟨hL _ h.1, fun l hl hne => ⟨hL _ (h.2 l hl hne).1, (h.2 l hl hne).2⟩⟩

theorem TL.congr {a : BalanceArgs} {L : List (BitVec 64 × Nat)} {t t' : BitVec 64} {b n b' n' : Nat → BitVec 64}
    (h : TL a L t b n) (ht : t' = t) (hb : ∀ l < 3, b' l = b l) (hn : ∀ l < 3, n' l = n l) : TL a L t' b' n' :=
  ⟨ht ▸ h.1, fun l hl hne => ⟨hb l hl ▸ (h.2 l hl hne).1, hn l hl ▸ (h.2 l hl hne).2⟩⟩

/-- `TL` at a cut from 779 on: the tuples' block in the frame's `600(%rsp)` (ghost 1075), layout `l`'s offsets and
count at `1304 + 32 l` and `1312 + 32 l (%rsp)` (ghosts `1163 + 4 l`, `1164 + 4 l`). -/
abbrev TLf (a : BalanceArgs) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop :=
  TL a L (g 1075) (fun l => g (1163 + 4 * l)) (fun l => g (1164 + 4 * l))

/-- **At `β`'s draw**: the push side's `16` (ghost 40); the tuples' block (33), the layouts' offsets (`43 + 4 l`,
their counts `44 + 4 l`) and `w`'s block (79) in `L`; the drawn `w` in its block, `β` in ghosts 128 to 130; the
layouts' offsets in memory. -/
def Q776 (a : BalanceArgs) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => g 40 = BitVec.ofNat 64 16 ∧ TL a L (g 33) (fun l => g (43 + 4 * l)) (fun l => g (44 + 4 * l)) ∧
    (g 79, 384) ∈ L ∧ WtsAt a 0 d.dmem (g 79) ∧ LimbsAt (drawn a 16) g 128 ∧ OV a 43 g d.dmem

/-- **The 384 bytes at ghost `r` apart from the layouts' offsets.** -/
def OA (a : BalanceArgs) (r : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ l < 3, sideBs a l ≠ [] → Apart (g r) 384 (g (1163 + 4 * l)) (8 * (sideBs a l).length)

/-- **After `count_weights`' `malloc(384)`** (779): RAX (ghost 31) null or a block of `L`; R13 (34) `16`, the
frame's bound `2^59 - 1` (1008); `TLf`; R12 (33) `w`'s block in `L`; RBP (32) and R15 (36) the pull side's count and
slice, the frame's `16`, `56` and `208(%rsp)` (1002, 1007, 1026) the count side's slice, the push side's count and
slice; RAX's block apart from `w`'s and the offsets; the drawn `w` in its block, `β` at `1216(%rsp)` (1152 to
1154); the layouts' offsets in memory. -/
def Q779 (a : BalanceArgs) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d =>
  (g 31 = 0 ∨ (g 31, 384) ∈ L ∧ Apart (g 31) 384 (g 33) 384 ∧ OA a 31 g) ∧ g 34 = BitVec.ofNat 64 16 ∧
    g 1008 = BitVec.ofNat 64 576460752303423487 ∧
    TLf a L g ∧ (g 33, 384) ∈ L ∧ g 32 = g 8 ∧ g 36 = g 2 ∧ g 1002 = g 9 ∧ g 1007 = g 3 ∧ g 1026 = g 4 ∧
    WtsAt a 0 d.dmem (g 33) ∧ LimbsAt (drawn a 16) g 1152 ∧ OV a 1163 g d.dmem

/-- **`count_weights`' block** (781): region 7 (ghost 1400) a block of `L`; R13 (33) `16`, the bound (1008);
`TLf`; R12 (32) `w`'s block in `L`, apart from region 7; RBP (31) and R15 (35) the pull side's count and slice; the
frame's words as at 779; the drawn `w` in its block, `β` at `1216(%rsp)`; the layouts' offsets in memory, apart
from region 7. -/
def Q781 (a : BalanceArgs) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d =>
  (g 1400, 384) ∈ L ∧ g 33 = BitVec.ofNat 64 16 ∧ g 1008 = BitVec.ofNat 64 576460752303423487 ∧
    TLf a L g ∧ (g 32, 384) ∈ L ∧ g 31 = g 8 ∧ g 35 = g 2 ∧ g 1002 = g 9 ∧ g 1007 = g 3 ∧ g 1026 = g 4 ∧
    Apart (g 1400) 384 (g 32) 384 ∧ WtsAt a 0 d.dmem (g 32) ∧ LimbsAt (drawn a 16) g 1152 ∧ OA a 1400 g ∧
    OV a 1163 g d.dmem

/-- `x` added to the blocks `L`, unless there. -/
def insB (x : BitVec 64 × Nat) (L : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  if x ∈ L then L else x :: L

theorem mem_insB_self (x : BitVec 64 × Nat) (L : List (BitVec 64 × Nat)) : x ∈ insB x L := by
  unfold insB
  split
  · assumption
  · exact List.mem_cons_self

theorem mem_insB_of {x y : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} (h : y ∈ L) : y ∈ insB x L := by
  unfold insB
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-- Two different blocks of a list pairwise apart are apart. -/
theorem pw_apart : ∀ {l : List (BitVec 64 × Nat)}, l.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) →
    ∀ {x y : BitVec 64 × Nat}, x ∈ l → y ∈ l → x ≠ y → Apart x.1 x.2 y.1 y.2
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: l, h, x, y, hx, hy, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact h.1 y h2
    · subst h2; exact apart_flip (h.1 x h1)
    · exact pw_apart h.2 h1 h2 hne

/-- **A live block added to `L`**: handed out since the entry, nonempty. -/
theorem Blocks.insB {σ0 σ : RtState} {m0 d : MachineData} {L : List (BitVec 64 × Nat)}
    (hB : Blocks σ0 m0 σ d L) (hd : LiveDisjoint σ) {x : BitVec 64 × Nat} (hx : x ∈ σ.live) (hpos : 0 < x.2)
    (hn : NewBlk σ0 m0 σ d x.1 x.2) : Blocks σ0 m0 σ d (insB x L) := by
  unfold Steps.insB
  split
  · exact hB
  · rename_i hxL
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy => pw_apart hd hx (hB.2 y hy).2.2 fun he => hxL (he ▸ hy), hB.1⟩,
      fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hpos, hn, hx⟩
    · exact hB.2 z hz

/-- Layout `l`'s offsets (ghost `43 + 4 l` at `β`'s draw) added to `L`, if the side has blocks. -/
def layIns (a : BalanceArgs) (g : Nat → BitVec 64) (l : Nat) (L : List (BitVec 64 × Nat)) :
    List (BitVec 64 × Nat) :=
  if sideBs a l = [] then L else insB (g (43 + 4 * l), 8 * (sideBs a l).length) L

theorem mem_layIns_of {a : BalanceArgs} {g : Nat → BitVec 64} {l : Nat} {L : List (BitVec 64 × Nat)}
    {y : BitVec 64 × Nat} (h : y ∈ L) : y ∈ layIns a g l L := by
  unfold layIns
  split
  · exact h
  · exact mem_insB_of h

/-- **Part A's blocks at `β`'s draw**: `w`'s, the tuples' and the layouts' offsets. -/
def L776 (a : BalanceArgs) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  layIns a g 2 (layIns a g 1 (layIns a g 0 (insB (g 33, 256) [(g 79, 384)])))

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem cB_rs : cB.rs = rsF ++ [(30, 240), (79, 384)] := rfl

/-- **Part A's facts at `β`'s draw as `BaseE`**: the `FiatShamirState` (region 7) an entry region, `w`'s block
(region 8) the one block. -/
theorem base776 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g st (rtRel σ0.own)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB (BaseE rt S σ0 m0 a [7] cB (Q776 a)) g st (rtRel σ0.own) := by
  obtain ⟨σ, ⟨hL, hls, hw, hnb, -⟩, -, hlimbs⟩ := hA.p
  obtain ⟨hdf, hargs, -, -, -, h40, -, hrt, h33l, h33n, hlay⟩ := hL
  have hb8 : (cB.envAt k g st.data).base 8 = g 79 :=
    Env.base_eq (show (cB.regions g)[8]? = some (g 79, 384) by rw [Cut.regions_get, cB_rs, rsF_eq]; rfl)
  have hwts : WtsAt a 0 st.data.dmem (g 79) := fun i hi => by
    refine bytesAt_of_limbsAt (hlimbs i (by omega)) fun kk hk t ht => ?_
    have hw : (⟨8, 8 * (3 * i + kk), 8, .var (80 + (3 * i + kk))⟩ : Write) ∈ cB.words :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨3 * i + kk, List.mem_range.mpr (by omega), rfl⟩)))
    have e := hA.m.known _ hw t ht
    rw [hb8] at e
    simp only [off]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + (8 * kk + t) = 8 * (3 * i + kk) + t by omega,
      show 80 + 3 * i + kk = 80 + (3 * i + kk) by omega]
    exact e
  have hd : LiveDisjoint σ := hrt.2.1.1.2.1
  have hB0 : Blocks σ0 m0 σ st.data [(g 79, 384)] :=
    ⟨List.pairwise_singleton _ _, fun x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨Nat.succ_pos _, hnb, hw⟩⟩
  have hBl : ∀ l < 3, ∀ {L}, Blocks σ0 m0 σ st.data L → Blocks σ0 m0 σ st.data (layIns a g l L) := by
    intro l hl L hBL
    unfold layIns
    split
    · exact hBL
    · rename_i hne
      obtain ⟨-, h44, -, -, hlv⟩ := hlay l hl
      obtain ⟨hlive, hnew⟩ := hlv.resolve_left hne
      exact Blocks.insB hBL hd hlive (Nat.mul_pos (by decide) (List.length_pos_iff.mpr hne)) hnew
  have hBL : Blocks σ0 m0 σ st.data (L776 a g) :=
    hBl 2 (by decide) (hBl 1 (by decide) (hBl 0 (by decide) (Blocks.insB hB0 hd h33l (by show (0 : Nat) < 256; decide)
        h33n)))
  have hsub : ∀ x ∈ insB (g 33, 256) [(g 79, 384)], x ∈ L776 a g := fun x hx =>
    mem_layIns_of (mem_layIns_of (mem_layIns_of hx))
  have hTL : TL a (L776 a g) (g 33) (fun l => g (43 + 4 * l)) (fun l => g (44 + 4 * l)) := by
    refine ⟨hsub _ (mem_insB_self _ _), fun l hl hne => ⟨?_, (hlay l hl).2.1⟩⟩
    have hself : ∀ {L}, (g (43 + 4 * l), 8 * (sideBs a l).length) ∈ layIns a g l L := fun {L} => by
      unfold layIns
      simp only [hne, ↓reduceIte]
      exact mem_insB_self _ _
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact mem_layIns_of (mem_layIns_of hself)
    · exact mem_layIns_of hself
    · exact hself
  have hdy : ∀ q ∈ cB.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ cB.born ∧ ∃ j n, cB.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n) := fun q hq => by
    simp only [cB, dirtyF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)
    · exact .inr (.inr ⟨by decide, 30, 240, rfl, le_refl _⟩)
    · exact .inr (.inr ⟨by decide, 79, 384, rfl, le_refl _⟩)
  have h30 := g30_eq h.toBalanceEntry hargs
  have hreg : RegOk σ0 S m0 cB (entryB ++ [7]) g (L776 a g) :=
    regOkE_of h hA cB_rs rfl (fun _ _ => rfl) cB_rs fun r b nr h7 hb => by
      rw [Cut.regions_get] at hb
      rcases Nat.lt_or_ge r 9 with h9 | h9
      · obtain rfl | rfl : r = 7 ∨ r = 8 := by omega
        · simp only [cB, rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          refine .inl ⟨List.mem_singleton_self _, fun i hi => ?_⟩
          rw [h30]
          have hp := ps240_in (a := a) (ProverAsm.Transcript.X64Tier.inRange_add (psOf m0) hi)
          obtain ⟨hno, hsc, hmp⟩ := ps_facts h.toBalanceEntry hp
          exact ⟨hmp, hno, hsc⟩
        · simp only [cB, rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inr ⟨by decide, (g 79, 384), hsub _ (mem_insB_of (List.mem_singleton_self _)), le_refl _,
            le_refl _⟩
      · have hlen : cB.rs.length ≤ r :=
            by rw [cB_rs, rsF_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [List.getElem?_eq_none hlen] at hb
        cases hb
  exact ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hdf, hargs, σ, L776 a g,
    ⟨hrt, hA.kept, hBL, fun p hp => input_kept h hS hA cB_rs rfl hdy hp, hls.1, hls.2.2.2⟩, hreg, h40, hTL,
    hsub _ (mem_insB_of (List.mem_singleton_self _)), hwts, hlimbs 16 (by decide),
    fun l hl => (hlay l hl).2.2.2.1⟩

omit [Host] in
/-- A condition a leaf holds. -/
theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ {x}, x ∈ l → P x
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hx => allOf_mem h.2 hx

/-- **A `malloc(n)`** from `A` (entry regions `entryB ++ XA`, its leaf writing none of `XA`) returning to `c.B`
(regions `rsF`, bounds `alignL`, no aliases): at `c.B` with `BaseE [] c.B Q'`, given `Q'` after the return from `Q`,
the blocks `got (RAX) n ++ L`, the state's facts at the call and after it, `A`'s regions and the blocks' bytes kept
across the call. -/
theorem malloc_step (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {A : Cut2} {XA : List Nat} {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {c : CallB}
    (hp7 : c.p = 7) (hcp : c.cp = []) (hrsB : c.B.rs = rsF ++ [])
    (hbdB : c.B.bounds = alignF ++ [120, 1144, 1224, 2088].map fun o => alignFactAt 0 o 16) (halB : c.B.aliases = [])
    {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) (hlimA : missesR XA lf = true)
    {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" c.B.i)
    {n : Nat} (hn : 0 < n) (hrdi : (reg st1.data .rdi).toNat = n)
    (hQ : ∀ (st2 : MachineState) σ σ1 L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A (entryB ++ XA) g L →
      StateB rt σ0 m0 a σ1 (got (reg st2.data .rax) n ++ L) st2.data →
      (∀ q, InBlk L q → st2.data.dmem.get? q = st1.data.dmem.get? q) → Q σ L g st.data →
      Q' σ1 (got (reg st2.data .rax) n ++ L) (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseE rt S σ0 m0 a [] c.B Q') (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  have hl7 : c.B.rs.length = 7 := by rw [hrsB, rsF_eq]; rfl
  have hpos : c.B.rs.all (0 < ·.2) = true := by rw [hrsB, rsF_eq]; decide
  have hborn : (List.range' 7 (c.B.rs.length - 7)).all
      (fun r => ([] : List Nat).contains r || c.B.born.contains r) = true := by rw [hl7]; rfl
  refine alloc_stepE (XB := []) h hSr hA hrsA hlabA hok hlimA hl hstop (Nat.le_of_eq hp7.symm) hcp hrsB hpos hborn hbdB
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; exact hn, h2⟩) hn (al := MallocAligned n)
    (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep _
  have h0 : (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c.B.regions _)[0]? = _
    rw [Cut.regions_get, hrsB, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some]
    rw [CallB.ghosts, gC_low (leafOk_call_low hok).2.1 (leafOk_call_low hok).2.2.1 _ _ (by decide : 17 < 31)]
    exact congrArg (fun x => some (x, fsz + 72)) (base17 hA)
  refine ⟨fun r b n h7 hb => (no_new hl7 h7 hb).elim, fun r hr => absurd hr List.not_mem_nil,
    fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim, fun q hq => (by rw [halB] at hq; cases hq),
    fun q hq => ?_, hQ st2 σ σ1 L hs1 hreg hs2 hkeep hq⟩
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  exact alignFact_ok h hS h0 (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
    (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **`count_weights`' `malloc(384)`** (778 to 779). -/
theorem e776 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB (BaseE rt S σ0 m0 a [7] cB (Q776 a)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk cB (.callTo call776) lf = true)
    (hchk : (missesR [7] lf && hasG cB c779 [31] wBvs lf && frameOnly lf) = true)
    {st1 : MachineState} (hl : lf.Holds (cB.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 779) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c779
      (BaseE rt S σ0 m0 a [] c779 (Q779 a)) g' st2 (rtRel σ0.own)) st1 := by
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hmiss, hgv⟩, hfo⟩ := hchk
  obtain ⟨hlim, hlow, hex, -⟩ := leafOk_call_low hok
  refine (malloc_step (c := call776) h hSr hmal hA cB_rs rfl rfl rfl rfl rfl rfl hok hmiss hl hstop (n := 384)
      (by decide)
    (by rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _
      (leafOk_call_arg hok (r := .rdi) (v := .lit 384) (by simp [call776]))]; rfl)
    fun st2 σ σ1 L hs1 hreg hs2 hkeep hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨h40, hTL, h79, hwts, hβ, hOV⟩ := hq
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hs1.2.2.1.2 x hx).2.1.2.1
  have hv : ∀ j v, (j, v) ∈ wBvs → j ≠ 31 →
      call776.ghosts cB lf.S (cB.envAt k g st.data) st2.data j = v.eval (cB.envAt k g st.data) :=
    fun j v hj h31 => gC_hasG hgv (by simp [call776, Ne.symm h31]) _ _ hj
  have hk1 := leaf_keepB h (by omega) hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOkE_of hlim hmiss) hfo
  have h33 : call776.ghosts cB lf.S (cB.envAt k g st.data) st2.data 33 = g 79 := hv 33 (.var 79) (by simp [wBvs])
      (by decide)
  have hlo : ∀ j < 31, call776.ghosts cB lf.S (cB.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_low hlow hex _ _ hj
  have hsub : ∀ x ∈ L, x ∈ got (reg st2.data .rax) 384 ++ L := fun x hx => List.mem_append_right _ hx
  have ho : ∀ l < 3, call776.ghosts cB lf.S (cB.envAt k g st.data) st2.data (1163 + 4 * l) = g (43 + 4 * l) := by
    intro l hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact hv 1163 (.var 43) (by simp [wBvs]) (by decide)
    · exact hv 1167 (.var 47) (by simp [wBvs]) (by decide)
    · exact hv 1171 (.var 51) (by simp [wBvs]) (by decide)
  refine ⟨?_, (hv 34 (.var 40) (by simp [wBvs]) (by decide)).trans h40, hv 1008 (.lit 576460752303423487)
      (by simp [wBvs]) (by decide),
    (hTL.mono hsub).congr (hv 1075 (.var 33) (by simp [wBvs]) (by decide)) (fun l hl => ?_) (fun l hl => ?_),
    by rw [hv 33 (.var 79) (by simp [wBvs]) (by decide)]; exact hsub _ h79,
    (hv 32 (.var 8) (by simp [wBvs]) (by decide)).trans (hlo 8 (by decide)).symm,
    (hv 36 (.var 2) (by simp [wBvs]) (by decide)).trans (hlo 2 (by decide)).symm,
    (hv 1002 (.var 9) (by simp [wBvs]) (by decide)).trans (hlo 9 (by decide)).symm,
    (hv 1007 (.var 3) (by simp [wBvs]) (by decide)).trans (hlo 3 (by decide)).symm,
    (hv 1026 (.var 4) (by simp [wBvs]) (by decide)).trans (hlo 4 (by decide)).symm,
    by rw [h33]; exact (hwts.keepL hs1.2.2.1 h79 hk1).keepL hs1.2.2.1 h79 hkeep,
    LimbsAt.move hβ fun kk hk => by
      rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
      · exact hv 1152 (.var 128) (by simp [wBvs]) (by decide)
      · exact hv 1153 (.var 129) (by simp [wBvs]) (by decide)
      · exact hv 1154 (.var 130) (by simp [wBvs]) (by decide),
    (hOV.keepL (c' := 43) hnwL (fun l hl hne => (hTL.2 l hl hne).1) (fun _ _ => rfl) hk1).keepL hnwL
      (fun l hl hne => (hTL.2 l hl hne).1) ho hkeep⟩
  · unfold OA
    simp only [CallB.ghosts, call776, gC_rax] at h33 ho ⊢
    by_cases h0 : reg st2.data .rax = 0
    · exact .inl h0
    · have hg : got (reg st2.data .rax) 384 = [(reg st2.data .rax, 384)] := ite_eq_right h0
      have hp := hs2.2.2.1.1
      rw [hg, List.singleton_append, List.pairwise_cons] at hp
      refine .inr ⟨by rw [hg]; exact List.mem_cons_self, by rw [h33]; exact hp.1 _ h79, fun l hl hne => ?_⟩
      rw [ho l hl]
      exact hp.1 _ (hTL.2 l hl hne).1
  · exact ho l hl
  · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact hv 1164 (.var 44) (by simp [wBvs]) (by decide)
    · exact hv 1168 (.var 48) (by simp [wBvs]) (by decide)
    · exact hv 1172 (.var 52) (by simp [wBvs]) (by decide)

/-- **At `β`'s draw** (`cB`): after `count_weights`' `malloc(384)`, at `c779`. -/
theorem step_cB (hp : Placed code k) (hmal : MallocSpec rt Sr) (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop} {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cB (PSm rt σ0 m0 a Q n 17) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c779
      (BaseE rt S σ0 m0 a [] c779 (Q779 a)) g st (rtRel σ0.own)) st := by
  have hB := base776 h (by omega) hA
  have hw := wB_ok
  have hc := wB_chk
  rw [wB] at hw hc
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true] at hw hc
  simp only [Bool.and_eq_true] at hw
  refine At2.walk hp hB (cuts := cutsC) (jt := jumpTargets) wB ⟨rfl, trivial⟩
    ⟨fun st1 hl => e776 h hSr hmal hB hw.2 (by simpa only [Bool.and_eq_true] using hc) hl rfl, trivial⟩

/-- **A table of `balanceRodata`** (its first `n` bytes) is apart from the frame with the stack arguments and from
the result. -/
theorem table_apart_start (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {t : Label × List UInt8} (ht : t ∈ balanceRodata) (hp : 0 < t.2.length) {n : Nat} (hn : n ≤ t.2.length) :
    Apart (Kraken.Labels.label! t.1).toBitVec n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
      Apart (Kraken.Labels.label! t.1).toBitVec n (reg m0 .rdi) 120 := by
  have hy := table_mem ht
  obtain ⟨⟨hnw, hst⟩, -, -⟩ := (h.regionsRo).entry (List.mem_append_right _ hy)
  have hargs := tables_apart h (List.mem_append_left _ List.mem_cons_self) hy
  have hres := tables_apart h (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) hy
  obtain ⟨hS0, -⟩ := stack_facts h.toBalanceEntry
  have h72 : (rspOf m0).toNat + 72 ≤ 2 ^ 64 := h.top
  have hfz : fsz = 2464 := rfl
  unfold Apart at hst hargs hres ⊢
  unfold NoWrap at hnw
  simp only [off] at hargs
  rw [toNat_add_ofNat _ _ (by omega)] at hargs
  rw [toNat_sub_ofNat hS0] at hst
  rw [toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)]
  dsimp only at hargs hres hst hnw ⊢
  simp only [hfz] at hst hargs hres hS ⊢
  generalize (rspOf m0).toNat = R at *
  constructor <;> omega

/-- **A table's byte is an entry byte.** -/
theorem table_entry (h : BalanceInputs rt S σ0 a m0) {t : Label × List UInt8} (ht : t ∈ balanceRodata)
    {i : Nat} (hi : i < t.2.length) : EntryByte σ0 S m0 ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
  have hb := table_byte h ht hi
  ⟨hb.1, hb.2.1, hb.2.2.1⟩

omit [Host] in
theorem one_mem : (oneLabel, wordsLE [1, 0, 0]) ∈ balanceRodata := by
  simp [balanceRodata, productsRodata]

omit [Host] in
theorem one_len : (wordsLE [1, 0, 0]).length = 24 := by decide

/-- **`count_weights`' block, nonnull** (779 to 781): region 7 the block, region 8 `F192::ONE`'s first 16 bytes. -/
theorem e779_781 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c779 (BaseE rt S σ0 m0 a [] c779 (Q779 a)) g st (rtRel σ0.own))
    {lf : Leaf} {wo : Option (List Write)}
    (hok : leafOk c779 (.edge c781 7 (some [(1400, .var 31), (31, .var 32), (32, .var 33), (33, .var 34),
      (34, .var 35), (35, .var 36), (1401, .label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51")]) wo) lf = true)
    {st' : MachineState} (hl : lf.Holds (c779.envAt k g st.data) k st') (hnz : g 31 ≠ 0)
    (hfo : frameOnly lf = true) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c781 (BaseE rt S σ0 m0 a [8] c781 (Q781 a))
      (gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hσ := leafOk_edge_sigma hok
  have hrsA : c779.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c781.rs = rsF ++ [(1400, 384), (1401, 16)] := rfl
  have hpos : c781.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c781.rs.length - 7)).all
      (fun r => ([8] : List Nat).contains r || c781.born.contains r) = true := by decide
  have hbd : c781.bounds = alignF ++ [120, 1144, 1224, 2088].map fun o => alignFactAt 0 o 16 := rfl
  have g1400 : gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data) 1400 = g 31 := by rw [hσ]; rfl
  have g1401 : gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data) 1401 =
      (Kraken.Labels.label! oneLabel).toBitVec := by rw [hσ]; rfl
  have hlow : ∀ j < 31, gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data) j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hreg7 : (c781.regions (gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data)))[7]? = some (g 31, 384) := by
    rw [Cut.regions_get, hrs, rsF_eq]; simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, g1400]
  have hreg8 : (c781.regions (gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data)))[8]? =
      some ((Kraken.Labels.label! oneLabel).toBitVec, 16) := by
    rw [Cut.regions_get, hrs, rsF_eq]; simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, g1401]
  have hl9 : c781.rs.length = 9 := rfl
  have hlen : ∀ {r b n}, (c781.regions (gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data)))[r]? = some (b, n) →
      r < 9 := fun {r b n} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
  obtain ⟨hapF, hapR⟩ := table_apart_start h hS one_mem (by rw [one_len]; decide) (n := 16) (by rw [one_len]; decide)
  have h0B : (c781.envAt k (gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c781.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  refine edge_stepE (XA := []) (XB := [8]) h hS hA hrsA rfl hrs hpos hborn hbd hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs' hreg hq => ?_
  obtain ⟨hL, hap31, hOA⟩ := hq.1.resolve_left hnz
  obtain ⟨x, hxL, -⟩ : ∃ x ∈ L, x = (g 31, 384) := ⟨_, hL, rfl⟩
  have hnew := (hs'.2.2.1.2 _ hL).2.1
  refine ⟨fun r b n h7 hb => ?_, fun r hr => ?_, fun r r2 b n b2 n2 h7 hne hx hb hb2 hro => ?_,
    fun q hq => ?_, fun q hq => ?_, show (_, 384) ∈ L by rw [g1400]; exact hL, ?_⟩
  rotate_right
  · obtain ⟨-, h34, h1008, hTL, h33, h32, h36, h1002, h1007, h1026, hwts, hβ, hOV⟩ := hq
    have hg : ∀ j ∈ [1008, 1075, 1163, 1164, 1167, 1168, 1171, 1172, 1002, 1007, 1026],
        gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data) j = g j := fun j hj => by
      rw [hσ]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hs : ∀ j v, (j, v) ∈ [(31, Sym.var 32), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)] →
        gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data) j = v.eval (c779.envAt k g st.data) :=
      fun j v hj => by
        rw [hσ]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have ho : ∀ l < 3, gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data) (1163 + 4 * l) = g (1163 + 4 * l) :=
      fun l hl => by rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact hg _ (by simp)
    refine ⟨(hs 33 (.var 34) (by simp)).trans h34, (hg 1008 (by simp)).trans h1008,
      hTL.congr (hg 1075 (by simp)) (fun l hl => ?_) (fun l hl => ?_), by rw [hs 32 (.var 33) (by simp)]; exact h33,
      (hs 31 (.var 32) (by simp)).trans (h32.trans (hlow 8 (by decide)).symm),
      (hs 35 (.var 36) (by simp)).trans (h36.trans (hlow 2 (by decide)).symm),
      (hg 1002 (by simp)).trans (h1002.trans (hlow 9 (by decide)).symm),
      (hg 1007 (by simp)).trans (h1007.trans (hlow 3 (by decide)).symm),
      (hg 1026 (by simp)).trans (h1026.trans (hlow 4 (by decide)).symm),
      by rw [g1400, hs 32 (.var 33) (by simp)]; exact hap31,
      by
        rw [hs 32 (.var 33) (by simp)]
        exact hwts.keepL hs'.2.2.1 h33 (leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hok)
          (limOkE_of (leafOk_edge_low hok).1 (List.all_eq_true.mpr fun _ _ => rfl)) hfo),
      LimbsAt.of3 (g' := gOf (sigmaOf c779 c781 lf.S) (c779.envAt k g st.data)) (v := 1152) hβ
        (by rw [hσ]; rfl) (by rw [hσ]; rfl) (by rw [hσ]; rfl),
      fun l hl hne => by rw [g1400, ho l hl]; exact hOA l hl hne,
      hOV.keepL (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) (fun l hl hne => (hTL.2 l hl hne).1) ho
        (leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hok)
          (limOkE_of (leafOk_edge_low hok).1 (List.all_eq_true.mpr fun _ _ => rfl)) hfo)⟩
    · exact ho l hl
    · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact hg _ (by simp)
  · obtain rfl | rfl : r = 7 ∨ r = 8 := by have := hlen hb; omega
    · rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨by decide, _, hL, le_refl _, le_refl _⟩
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨List.mem_singleton_self _, fun i hi => table_entry h one_mem (by rw [one_len]; omega)⟩
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨by decide, by decide, fun b n hb => ?_⟩
    rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hy := table_mem one_mem
    obtain ⟨⟨hnw, -⟩, -, -⟩ := (h.regionsRo).entry (List.mem_append_right _ hy)
    refine ⟨fun i hi => hs'.2.1.getRt (table_byte h one_mem (by rw [one_len]; omega)).2.1
      (table_byte h one_mem (by rw [one_len]; omega)).1, ?_, fun i hi =>
      (table_byte h one_mem (by rw [one_len]; omega)).2.2.2.2⟩
    unfold NoWrap at hnw ⊢
    dsimp only at hnw
    rw [one_len] at hnw
    omega
  · have hr8 : r = 8 ∨ r = 7 := by have := hlen hb; omega
    rcases hr8 with rfl | rfl
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hr2 := hlen hb2
      rcases Nat.lt_or_ge r2 7 with h27 | h27
      · rcases c0_reg h hA hrsA rfl h27 (b := b2) (n := n2) (by
          rw [Cut.regions_get, hrsA, List.getElem?_append_left (by rw [rsF_eq]; exact h27), ← rsF_regions hlow h27,
            ← List.getElem?_append_left (by rw [rsF_eq]; exact h27), ← hrs, ← Cut.regions_get]; exact hb2)
          with ⟨rfl, rfl, rfl⟩ | ⟨h0, he⟩
        · exact hapF
        · obtain rfl | hr2' : r2 = 1 ∨ 2 ≤ r2 := by omega
          · have hb1 : b2 = reg m0 .rdi ∧ n2 = 120 := by
              rw [Cut.regions_get, hrs, rsF_eq] at hb2
              simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hb2
              exact ⟨hb2.1 ▸ (hlow 5 (by decide)).symm ▸ (hA.fixed.regs .rdi).symm ▸ rfl, hb2.2.symm⟩
            obtain ⟨rfl, rfl⟩ := hb1
            exact hapR
          · exfalso
            rcases hro with hro | hro
            · exact hro (by decide)
            · refine hro ?_
              rcases (show r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 ∨ r2 = 6 by omega) with rfl | rfl | rfl | rfl | rfl <;>
                decide
      · obtain rfl : r2 = 7 := by omega
        rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact LayoutTables.apart_of_new (by decide) (fun i hi => (hnew.2.2 i hi).1) (by decide)
          (fun i hi => ⟨(table_byte h one_mem (by rw [one_len]; omega)).1,
            (table_byte h one_mem (by rw [one_len]; omega)).2.1⟩) |> apart_flip
    · exfalso
      rcases hx with hx | ⟨h72, hx⟩
      · exact absurd hx (by decide)
      · obtain rfl : r2 = 8 := by have := hlen hb2; omega
        exact hx (List.mem_singleton_self _)
  · simp only [c781, List.mem_singleton] at hq
    subst hq
    show (Kraken.Labels.label! oneLabel).toBitVec = _ + BitVec.ofInt 64 0
    rw [Env.base_eq (show (c781.envAt k _ st'.data).regions[8]? = _ from hreg8), BitVec.ofInt_ofNat, BitVec.add_zero]
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **After `count_weights`' `malloc(384)`** (`c779`): a stop, or the block at `c781`. -/
theorem step_c779 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c779 (BaseE rt S σ0 m0 a [] c779 (Q779 a)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c781 (BaseE rt S σ0 m0 a [8] c781 (Q781 a)) g st (rtRel σ0.own)) st :=
          by
  have hw := w779_ok
  have hc := w779_chk
  rw [w779] at hw hc
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨-, h1, h2⟩ := hw
  have hfo2 := hc.2
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  refine At2.walk hp hA (cuts := cutsC) (jt := jumpTargets) w779 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e779_781 h hS hA h2 hl (nz_of_test hl.2.1) hfo2⟩), trivial⟩

omit [Host] in
/-- `x << 4` at 64 bits, `16 x` below `2^64`. -/
theorem shl4_apply (x : BitVec 64) (h : 16 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 4)).toNat = 16 * x.toNat := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Part A's facts at the cuts from 871 to 1159**: `TLf`; side `s`'s words at `1888 + 64 s (%rsp)` (ghosts
`1236 + 8 s` to `1240 + 8 s`): its blocks' slice and count the entry's (`sG s`, `lG s`), its weights' block of 384
bytes in `L`, their count `16`. -/
def PA (a : BalanceArgs) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop :=
  TLf a L g ∧ ∀ s < 3, g (1236 + 8 * s) = g (sG s) ∧ g (1237 + 8 * s) = g (lG s) ∧ (g (1239 + 8 * s), 384) ∈ L ∧
    g (1240 + 8 * s) = BitVec.ofNat 64 16

omit [Host] in
/-- `WV`'s ghosts are `keepA`'s. -/
theorem keepA_wv : ∀ j ∈ wvG, j ∈ keepA := by decide

omit [Host] in
theorem sG_lt : ∀ s, sG s < 31 ∧ lG s < 31
  | 0 => ⟨by decide, by decide⟩
  | 1 => ⟨by decide, by decide⟩
  | _ + 2 => by simp [sG, lG]

omit [Host] in
/-- `PA` in more blocks, under ghosts that agree on `keepA` and below 31. -/
theorem PA.keep {a : BalanceArgs} {L L' : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} (h : PA a L g)
    (hL : ∀ x ∈ L, x ∈ L') (hk : ∀ j ∈ keepA, g' j = g j) (hlo : ∀ j < 31, g' j = g j) : PA a L' g' := by
  have hk' : ∀ j, j ∈ keepA → g' j = g j := hk
  refine ⟨(h.1.mono hL).congr (hk' _ (by decide)) (fun l hl => ?_) (fun l hl => ?_), fun s hs => ?_⟩
  · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact hk' _ (by decide)
  · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact hk' _ (by decide)
  · obtain ⟨h1, h2, h3, h4⟩ := h.2 s hs
    have e : ∀ j ∈ [1236 + 8 * s, 1237 + 8 * s, 1239 + 8 * s, 1240 + 8 * s], g' j = g j := fun j hj =>
      hk' j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
          rcases hj with rfl | rfl | rfl | rfl <;> decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e (1236 + 8 * s) (by simp), hlo _ (sG_lt s).1]; exact h1
    · rw [e (1237 + 8 * s) (by simp), hlo _ (sG_lt s).2]; exact h2
    · rw [e (1239 + 8 * s) (by simp)]; exact hL _ h3
    · rw [e (1240 + 8 * s) (by simp)]; exact h4

/-- **The columns' block** (871): RAX (ghost 31) null or the newest block of `L`, of `16 (g 36)` bytes, the tuples',
the weights' and the offsets' blocks older ones; `g 36` the columns (`g 25`) and `16`, below `2^59`; R13 (34) `16`;
`PA`. -/
def Q871 (a : BalanceArgs) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ =>
  (g 31 = 0 ∨ ∃ L', L = (g 31, 16 * (g 36).toNat) :: L' ∧ (g 1075, 256) ∈ L' ∧ WL a .nil L' g) ∧
    0 < (g 36).toNat ∧
    (g 36).toNat < 2 ^ 59 ∧ (g 36).toNat = (g 25).toNat + 16 ∧ g 34 = BitVec.ofNat 64 16 ∧ PA a L g

omit [Host] in
/-- Part A's blocks hold what `WV` reads, with no `LeafBlock` yet. -/
theorem PA.wl {a : BalanceArgs} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (h : PA a L g) : WL a .nil L g :=
  ⟨fun s hs => (h.2 s hs).2.2.1, fun l hl hne => (h.1.2 l hl hne).1, .inl rfl, fun _ hx => absurd hx List.not_mem_nil⟩

/-- **A word of a table**, in a cut's region at its label: the table's (the cut's dirty ranges the frame, the result
or born regions). -/
theorem table_load (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : A.rs = rsF ++ rest) (hlab : A.labels = labsF)
    (hd : ∀ q ∈ A.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ A.born ∧ ∃ j n, A.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n))
    {t : Label × List UInt8} (ht : t ∈ balanceRodata) {ws : List Nat} (hws : t.2 = wordsLE ws)
    (hlt : ∀ w ∈ ws, w < 2 ^ 64) {r n : Nat} (hr : (A.regions g)[r]? = some ((Kraken.Labels.label! t.1).toBitVec, n))
    {i : Nat} (hi : i < ws.length) :
    (A.envAt k g st.data).load r (8 * i) 8 = BitVec.ofNat 64 ws[i] := by
  obtain ⟨⟨hb, -⟩, hbuf⟩ := h.tables t ht
  have hb' : BytesAt st.data.dmem (Kraken.Labels.label! t.1).toBitVec (wordsLE ws) := fun j hj => by
    have hj' : j < t.2.length := by rw [hws]; exact hj
    rw [table_kept h hS hA hrs hlab hd ht hj', hb j hj']
    simp only [hws]
  have hnw : NoWrap (Kraken.Labels.label! t.1).toBitVec (8 * ws.length) := by
    have := hbuf.2.1; rwa [hws, length_wordsLE] at this
  exact ProverAsm.Bus.X64.Coarsen.load_usize hr ((usizesAt_of_wordsLE hb' hnw hlt).2 i hi)

omit [Host] in
/-- The words `countW` writes: `1`, then zeros. -/
theorem countW_get {q : Nat} (hq : q < 48) :
    ⟨7, 8 * q, 8, if q = 0 then Sym.load 8 0 8 else if q = 1 then .load 8 8 8 else .lit 0⟩ ∈ countW := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | h2
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨q - 2, List.mem_range.mpr (by omega), ?_⟩)
    rw [show 16 + 8 * (q - 2) = 8 * q by omega]

/-- **The columns' `malloc`** (781 to 871): `16 (n + 16)` bytes, `n` the columns, checked below `2^63`; the count
side's weights written into `count_weights`' block (`countW`), `w`'s block kept. -/
theorem e781 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c781 (BaseE rt S σ0 m0 a [8] c781 (Q781 a)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c781 (.callTo call781) lf = true)
    (hchk : (missesR [8] lf && lf.conds.contains (.or (.cmp .ult .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008))
      (.cmp .eq .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008)), true) &&
      hasG c781 c871 [31] w781vs lf && onlyR 7 lf && wordsChk lf.S false countW) = true)
    {st1 : MachineState} (hl : lf.Holds (c781.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 871) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c871
      (BaseE rt S σ0 m0 a [] c871 (WQ a .nil (Q871 a))) g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hmiss, hcond⟩, hg⟩, hon⟩, hwc⟩ := hchk
  obtain ⟨-, hargs, σ, L, -, -, -, h33, h1008, -⟩ := hA.p
  have hc : SBool.eval (c781.envAt k g st.data) (.or (.cmp .ult .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008))
      (.cmp .eq .W64 (.bin .add .W64 (.var 25) (.var 33)) (.var 1008))) = true :=
    allOf_mem hl.2.1 (List.contains_iff_mem.mp hcond)
  have hx : (g 25 + g 33).toNat ≤ 576460752303423487 := by
    have h8 : (g 1008).toNat = 576460752303423487 := by rw [h1008]; rfl
    simp only [SBool.eval, Sym.eval, cmp_ult, cmp_eq, add_eq, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hc
    rcases hc with hc | hc
    · exact Nat.le_of_lt (h8 ▸ hc)
    · exact (congrArg BitVec.toNat hc).trans h8 |>.le
  have hcols := h.inputsAt.2.2.2.2.2.2.1
  have hn3 := h.inputsAt.2.2.2.2.2.2.2.1
  have hnw := hcols.1
  unfold NoWrap at hnw
  have hlen : (g 25).toNat = a.cols.length := by
    rw [args_ofNat h hargs (k := 2) (by decide), BitVec.toNat_ofNat, hn3, Nat.mod_eq_of_lt (by omega)]
  have hxv : (g 25 + g 33).toNat = a.cols.length + 16 := by
    rw [BitVec.toNat_add, hlen, h33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have h36 : ∀ d, call781.ghosts c781 lf.S (c781.envAt k g st.data) d 36 = g 25 + g 33 := fun d =>
    (gC_hasG hg rfl _ _ List.mem_cons_self).trans (add_eq _ _)
  obtain ⟨hlim, hlow, hex, -⟩ := leafOk_call_low hok
  refine (malloc_step (c := call781) h hSr hmal hA rfl rfl rfl rfl rfl rfl rfl hok hmiss hl hstop
    (n := 16 * (a.cols.length + 16)) (by omega) ?_ fun st2 σ σ1 L hs1 hreg hs2 hkeep hq => ?_).mono fun _ h => ⟨_, h⟩
  · rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi)
      (v := Sym.bin .shl .W64 (Sym.bin .add .W64 (.var 25) (.var 33)) (.lit 4)) List.mem_cons_self)]
    show (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 25) (g 33)) (BitVec.ofNat 64 4)).toNat = _
    rw [add_eq, shl4_apply _ (by rw [hxv]; omega), hxv]
  obtain ⟨h1400, -, -, hTL, h32, h31, h35, h1002, h1007, h1026, hap, hwts, hβ, hOA, hOV⟩ := hq
  have hv : ∀ j v, (j, v) ∈ w781vs → j ≠ 31 →
      call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data j = v.eval (c781.envAt k g st.data) :=
    fun j v hj h31 => gC_hasG hg (by simp [call781, Ne.symm h31]) _ _ hj
  have hlo : ∀ j < 31, call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_low hlow hex _ _ hj
  have hb7 : (c781.envAt k g st.data).base 7 = g 1400 := Env.base_eq (show (c781.regions g)[7]? = some (g 1400, 384) by
    rw [Cut.regions_get, show c781.rs = rsF ++ [(1400, 384), (1401, 16)] from rfl, rsF_eq]; rfl)
  have hsub : ∀ x ∈ L, x ∈ got (reg st2.data .rax) (16 * (a.cols.length + 16)) ++ L := fun x hx =>
    List.mem_append_right _ hx
  have h36' : (call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data 36).toNat = a.cols.length + 16 := by
    rw [h36, hxv]
  have hvar : ∀ j j', (j, Sym.var j') ∈ w781vs → j ≠ 31 →
      call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data j = g j' := fun j j' hj h31 => hv j _ hj h31
  have ho : ∀ l < 3, call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data (1163 + 4 * l) = g (1163 + 4 * l) := by
    intro l hl
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact hvar _ _ (by simp [w781vs]) (by decide)
  have h1255 : call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data 1255 = g 1400 := by
    rw [hv 1255 (.ptr 7 0) (by simp [w781vs]) (by decide)]
    show (c781.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [hb7, BitVec.ofInt_ofNat, BitVec.add_zero]
  -- the weights' blocks after the leaf: `w`'s kept, `count_weights`' written
  have hB1 := hs1.2.2.1
  have hnw14 := (hB1.2 _ h1400).2.1.2.1
  have h7 : (c781.regions g)[7]? = some (g 1400, 384) := by
    rw [Cut.regions_get, show c781.rs = rsF ++ [(1400, 384), (1401, 16)] from rfl, rsF_eq]; rfl
  have hk7 : ∀ {b n}, InL L b n → Apart (g 1400) 384 b n → Agree st.data.dmem st1.data.dmem b n :=
    fun hin hap => leaf_keep7 h hS hA hreg hB1 hl.1 (leafOk_call_within hok) (limOkE_of hlim hmiss) h7 rfl hnw14 hon hin
      hap
  have hkw : Agree st.data.dmem st1.data.dmem (g 32) 384 := hk7 ⟨_, h32, le_refl _, le_refl _⟩ hap
  have hO1 : OV a 1163 g st1.data.dmem := fun l hl => by
    refine usizesAt_of_eq (hOV l hl) fun i hi => ?_
    rw [offsets_len] at hi
    have hne : sideBs a l ≠ [] := fun h0 => by rw [h0] at hi; exact absurd hi (Nat.not_lt_zero _)
    exact hk7 ⟨_, (hTL.2 l hl hne).1, le_refl _, le_refl _⟩ (hOA l hl hne) i hi
  have hcount : WtsAt a 2 st1.data.dmem (g 1400) := by
    have hr8 : (c781.regions g)[8]? = some ((Kraken.Labels.label! oneLabel).toBitVec, 16) := by
      have hal := hA.m.aliases (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51") 8 0 rfl
      have hb8 : (c781.envAt k g st.data).base 8 = g 1401 := Env.base_eq (show (c781.regions g)[8]? = some (g 1401,
          16) by
        rw [Cut.regions_get, show c781.rs = rsF ++ [(1400, 384), (1401, 16)] from rfl, rsF_eq]; rfl)
      rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
      rw [Cut.regions_get, show c781.rs = rsF ++ [(1400, 384), (1401, 16)] from rfl, rsF_eq]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some]
      rw [← hal]
      rfl
    have hd781 : ∀ q ∈ c781.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
        (q.1 ∈ c781.born ∧ ∃ j n, c781.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n) := fun q hq => by
      simp only [c781, dirtyF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr (.inl ⟨rfl, le_refl _⟩)
      · exact .inr (.inr ⟨by decide, 1400, 384, rfl, le_refl _⟩)
    have hl0 : (c781.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 1 := by
      simpa using table_load h hS hA rfl rfl hd781 one_mem rfl (by decide) hr8 (i := 0) (by decide)
    have hl1 : (c781.envAt k g st.data).load 8 8 8 = BitVec.ofNat 64 0 := by
      simpa using table_load h hS hA rfl rfl hd781 one_mem rfl (by decide) hr8 (i := 1) (by decide)
    have hr7 : (c781.envAt k g st.data).regions[7]? = some (g 1400, 384) := by
      show (c781.regions g)[7]? = _
      rw [Cut.regions_get, show c781.rs = rsF ++ [(1400, 384), (1401, 16)] from rfl, rsF_eq]; rfl
    intro i hi
    refine bytesAt_of_limbsAt (limbsAt_count i hi) fun kk hk t ht => ?_
    have hw := countW_get (q := 3 * i + kk) (by omega)
    have e := word_after hl.1 hwc hw hr7 (by show 8 * (3 * i + kk) + 8 ≤ 384; omega) (by intro hf; cases hf) t ht
    simp only [off]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + (8 * kk + t) = 8 * (3 * i + kk) + t by omega]
    refine e.trans ?_
    congr 2
    show Sym.eval _ (if 3 * i + kk = 0 then Sym.load 8 0 8 else if 3 * i + kk = 1 then .load 8 8 8 else .lit 0) =
      BitVec.ofNat 64 (if 3 * i + kk = 0 then 1 else 0)
    rcases (by omega : 3 * i + kk = 0 ∨ 3 * i + kk = 1 ∨ 2 ≤ 3 * i + kk) with h0 | h1 | h2
    · rw [ite_eq_left h0, ite_eq_left h0]; exact hl0
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_right (by omega)]; exact hl1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  refine ⟨⟨?_, by rw [h36']; omega, by rw [h36']; omega, by rw [h36', hlo 25 (by decide), hlen],
    (hv 34 (.var 33) (by simp [w781vs]) (by decide)).trans h33, ?_, fun s hs => ?_⟩, fun s hs => ?_,
    hO1.keepL (fun x hx => (hB1.2 x hx).2.1.2.1) (fun l hl hne => (hTL.2 l hl hne).1) ho hkeep,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · have hw3 : ∀ s < 3, (call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data (1239 + 8 * s), 384) ∈ L :=
      fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
        · show (call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data 1239, 384) ∈ L
          rw [hvar 1239 32 (by simp [w781vs]) (by decide)]; exact h32
        · show (call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data 1247, 384) ∈ L
          rw [hvar 1247 32 (by simp [w781vs]) (by decide)]; exact h32
        · show (call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data 1255, 384) ∈ L
          rw [h1255]; exact h1400
    have hWL : WL a .nil L (call781.ghosts c781 lf.S (c781.envAt k g st.data) st2.data) :=
      ⟨hw3, fun l hl hne => by rw [ho l hl]; exact (hTL.2 l hl hne).1, .inl rfl, fun _ hx => absurd hx List.not_mem_nil⟩
    rw [h36', hvar 1075 1075 (by simp [w781vs]) (by decide)]
    simp only [CallB.ghosts, call781, gC_rax] at hWL ⊢
    unfold got
    split
    · exact .inl ‹_›
    · exact .inr ⟨L, rfl, hTL.1, hWL⟩
  · refine (hTL.mono hsub).congr (hvar 1075 1075 (by simp [w781vs]) (by decide)) ho (fun l hl => ?_)
    · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
        exact hvar _ _ (by simp [w781vs]) (by decide)
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · exact ⟨(hvar 1236 1026 (by simp [w781vs]) (by decide)).trans (h1026.trans (hlo 4 (by decide)).symm),
        (hvar 1237 1007 (by simp [w781vs]) (by decide)).trans (h1007.trans (hlo 3 (by decide)).symm),
        by rw [hvar 1239 32 (by simp [w781vs]) (by decide)]; exact hsub _ h32,
        hv 1240 (.lit 16) (by simp [w781vs]) (by decide)⟩
    · exact ⟨(hvar 1244 35 (by simp [w781vs]) (by decide)).trans (h35.trans (hlo 2 (by decide)).symm),
        (hvar 1245 31 (by simp [w781vs]) (by decide)).trans (h31.trans (hlo 8 (by decide)).symm),
        by rw [hvar 1247 32 (by simp [w781vs]) (by decide)]; exact hsub _ h32,
        hv 1248 (.lit 16) (by simp [w781vs]) (by decide)⟩
    · refine ⟨(hvar 1252 1002 (by simp [w781vs]) (by decide)).trans (h1002.trans (hlo 9 (by decide)).symm),
        (hvar 1253 23 (by simp [w781vs]) (by decide)).trans (hlo 23 (by decide)).symm, ?_,
        hv 1256 (.lit 16) (by simp [w781vs]) (by decide)⟩
      rw [h1255]
      exact hsub _ h1400
  · -- `WV`: the weights kept across `malloc`, `β` from `1216(%rsp)`
    have hw0 : WtsAt a 0 st1.data.dmem (g 32) := hwts.keep hkw
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · refine ⟨?_, LimbsAt.move hβ fun kk hk => ?_⟩
      · rw [hvar 1239 32 (by simp [w781vs]) (by decide)]
        exact hw0.keepL hB1 h32 hkeep
      · rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl <;>
          exact hvar _ _ (by simp [w781vs]) (by decide)
    · refine ⟨?_, LimbsAt.move hβ fun kk hk => ?_⟩
      · rw [hvar 1247 32 (by simp [w781vs]) (by decide)]
        exact (hw0.side (by decide) (by decide)).keepL hB1 h32 hkeep
      · rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl <;>
          exact hvar _ _ (by simp [w781vs]) (by decide)
    · refine ⟨?_, limbsAt_zero fun kk hk => ?_⟩
      · rw [h1255]
        exact hcount.keepL hB1 h1400 hkeep
      · rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl <;>
          exact hv _ (.lit 0) (by simp [w781vs]) (by decide)

/-- **`count_weights`' block** (`c781`): after the columns' `malloc`, at `c871`, or a stop. -/
theorem step_c781 (hp : Placed code k) (hmal : MallocSpec rt Sr) (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c781 (BaseE rt S σ0 m0 a [8] c781 (Q781 a)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0)
      c871 (BaseE rt S σ0 m0 a [] c871 (WQ a .nil (Q871 a))) g st (rtRel σ0.own)) st := by
  have hw := w781_ok
  have hc := w781_chk
  rw [w781] at hw hc
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, List.take_succ_cons, List.take_zero] at hw hc
  simp only [Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h2' := h2
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h2'
  refine At2.walk hp hA (cuts := cutsC) (jt := jumpTargets) w781 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 hl => (e781 h hSr hmal hA h1 hc hl rfl).mono fun _ h => .inr h,
     fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h2'.2 (by decide) hl.2.2).mono fun _ h => .inl h, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
