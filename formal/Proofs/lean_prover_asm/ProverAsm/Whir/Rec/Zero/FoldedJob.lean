module

public import ProverAsm.Whir.Rec.Zero.PatternsJob
public import ProverAsm.Whir.Rec.Zero.FoldJobDef
public meta import ProverAsm.Whir.Rec.Zero.Sites
public meta import ProverX64V3Clmul.Whir.FoldLanes.Contract
import all ProverAsm.Whir.Rec.Zero.JobWalks
import ProverAsm.Model.Whir.StackOpen.Table
import ProverAsm.Whir.Rec.Weights.GlueMem
import ProverAsm.Whir.Open.Free
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The folded lanes (x86-64)

`folded_job`: from the job's layout (directive 1930, `AtFolding`) each run comes to directive 2065 (`AtFolded`): the output holds the sum of the lanes, each times its weight. RAX holds the address of `IN_TASK`
at the cut, as directive 1929 loads it; RBP still holds the output's length at the end.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (itAt Lead GotRun)
open ProverX64V3Clmul.Whir.Chunks (ChunkJob shuffle)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverX64V3Clmul.Whir.FoldLanes (FoldLanesAt foldLanesLabel laneOf wtOf foldLanes_new)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The address of lane `l` of the stack. -/
def laneAt (a : RecArgs) (l : Nat) : BitVec 64 := off a.stackBuf (8 * (l * 2 ^ a.laneVars))

/-- **Where the job finds its data**: the lanes' vector `v` is in the frame, `b` is the output. -/
def at57 (m0 : MachineData) (a : RecArgs) (v b : BitVec 64) : FoldLanesAt := ⟨⟨fr m0 288, fr m0 400, fr m0 752, fr m0 3136, b⟩, fr m0 136, fr m0 960, v, laneAt a⟩

/-- The lanes with their weights. -/
def lanesOf (a : RecArgs) (threads : Nat) : List (E × List K) := (List.range a.nLanes).map fun l ↦ ((laneWeights a threads).getD l 0, (List.range (2 ^ a.laneVars)).map fun x ↦ a.stack.toArray.getD (l * 2 ^ a.laneVars + x) 0)

/-- The read-only data that it reads. -/
def ro57 [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf ".LCPI669_0", 32)]

/-- The words of the frame that it reads besides the chain. -/
def fr57 : List (Nat × Nat) := [(752, 8), (136, 8), (968, 16)]

end

public section

theorem tab57 : (".LCPI669_0", shuffle ++ shuffle) ∈ recTables := by heavy_decide
theorem vt57 : (site57.vt, foldLanesLabel) ∈ whirVtables := by heavy_decide

section
variable {a : RecArgs} {threads : Nat}

/-- Three blocks in front. -/
theorem app3 {α : Type} (x y z : α) (A B C : List α) : [x, y, z] ++ A ++ B ++ C = x :: y :: z :: (A ++ B ++ C) := rfl

theorem getD_toL (x : Array E) (i : Nat) : x.toList.getD i 0 = x.getD i 0 := by rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]

theorem lanesOf_length : (lanesOf a threads).length = a.nLanes := by unfold lanesOf; rw [List.length_map, List.length_range]

theorem lanesOf_get {i : Nat} (hi : i < a.nLanes) :
    (lanesOf a threads).getD i (0, []) = ((laneWeights a threads).getD i 0, (List.range (2 ^ a.laneVars)).map fun x ↦ a.stack.toArray.getD (i * 2 ^ a.laneVars + x) 0) := by
  unfold lanesOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem lane_len {i : Nat} (hi : i < a.nLanes) : (laneOf (lanesOf a threads) i).length = 2 ^ a.laneVars := by
  unfold laneOf
  rw [lanesOf_get hi, List.length_map, List.length_range]

/-- Bytes of a middle part. -/
theorem bytes_mid {d : DataMem} {p : BitVec 64} {xs ys zs : List UInt8} (h : BytesAt d p (xs ++ ys ++ zs)) : BytesAt d (off p xs.length) ys := fun i hi ↦ by
  have := h (xs.length + i) (by simp only [List.length_append]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this, List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (Nat.le_add_right _ _)]
  congr 2
  exact Nat.add_sub_cancel_left _ _

/-- **A lane of the stack.** -/
theorem ks_lane {d : DataMem} {p : BitVec 64} {xs : List K} {o n : Nat} (h : KsAt d p xs) (h0 : 0 < n) (ho : o + n ≤ xs.length) : KsAt d (off p (8 * o)) ((List.range n).map fun x ↦ xs.toArray.getD (o + x) 0) := by
  have e : (List.range n).map (fun x ↦ xs.toArray.getD (o + x) 0) = (xs.drop o).take n := by
    refine List.ext_getElem? fun i ↦ ?_
    rw [List.getElem?_map]
    by_cases hi : i < n
    · rw [List.getElem?_range hi, List.getElem?_take_of_lt hi, List.getElem?_drop, Option.map_some, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
      rfl
  have hx : xs = xs.take o ++ (xs.drop o).take n ++ (xs.drop o).drop n := by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hl : ((xs.take o).flatMap K.toBytes).length = 8 * o := by rw [length_flatMap K_length, List.length_take, Nat.min_eq_left (by omega)]
  rw [e]
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold NoWrap at h1 ⊢
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  · have h2 := h.2
    rw [hx, List.flatMap_append, List.flatMap_append] at h2
    have := bytes_mid h2
    rwa [hl] at this

/-- The number of the tasks. -/
theorem tasks57 {n q : Nat} (h : n = 512 * q) (hn : n < 2 ^ 62) : BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 504)) (BitVec.ofNat 64 9) = BitVec.ofNat 64 ((n + 512 - 1) / 512) := by
  rw [add_nat]
  have e : ∀ x : Nat, x < 2 ^ 64 → BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 9) = BitVec.ofNat 64 (x / 512) := fun x hx ↦ by
    refine BitVec.eq_of_toNat_eq ?_
    simp [BinOp.apply, low_W64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := Nat.div_le_self x 512
    have h1 : x % 18446744073709551616 = x := Nat.mod_eq_of_lt hx
    have h2 : x / 512 % 18446744073709551616 = x / 512 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this hx)
    rw [h1, h2]
    rfl
  rw [e _ (by omega)]
  congr 1
  omega

theorem two_threads' {perf eff T : Nat} (hT : T = perf + eff) (h56 : T < 2 ^ 56) (h : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 2) = false) : 2 ≤ T := by
  rw [add_nat, ult_nat (by omega) (by decide), decide_eq_false_iff_not] at h
  omega

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {threads : Nat} {own X : List (BitVec 64 × Nat)} {w v b : BitVec 64} {ps : ProverAsm.Model.Transcript.ProverState}

/-- **The stack's words at a cut**, in a held block. -/
theorem stack_now (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (h : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp X ps m) :
    KsAt m.dmem a.stackBuf a.stack ∧ Held (stayBlocks a m0.dmem) a.stackBuf (8 * a.stack.length) ∧ a.stack.length = a.nLanes * 2 ^ a.laneVars ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨cap, v0, -, -, v1, -⟩, hk⟩, hl, h1, h64, -⟩ := hE.pre
  have h0 : 0 < a.stack.length := by rw [hl]; exact Nat.mul_pos h1 (Nat.two_pow_pos _)
  have hh : Held (stayBlocks a m0.dmem) a.stackBuf (8 * a.stack.length) := by
    refine .inr ⟨(a.stackBuf, 8 * cap), List.mem_append_left _ ?_, rfl, Nat.mul_le_mul_left _ v1⟩
    unfold RecArgs.taken
    rw [usize_word v0]
    exact List.mem_filter.mpr ⟨List.mem_append_left _ List.mem_cons_self, decide_eq_true (by show 0 < 8 * cap; omega)⟩
  exact ⟨(Eqs.ofOwn h.same hh).ks hk, hh, hl, h1, h64⟩

/-- **What the job reads**, at the cut. -/
theorem lanes_src (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (Z : ZeroSizes a threads) (hb : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp X ps m)
    (hv : FrWords m0 960 [a.nLanes, v.toNat, a.nLanes] m) (hvw : NoWrap v (40 * a.nLanes)) (hL : LaneVec a threads v m) (hc : FrWord m0 136 (frA m0 960) m ∧ FrWord m0 752 (frA m0 136) m)
    (hg : ∀ q, InRange b (24 * 2 ^ a.laneVars) q → ¬ InRange (gotAddr "memset") 8 q) : (foldQ (at57 m0 a v b) (lanesOf a threads) (2 ^ a.laneVars)).Src m.dmem := by
  have hr := H.rsp
  have hrf : recFrame = 7816 := rfl
  have nw : ∀ o n, o + n ≤ recFrame → NoWrap (fr m0 o) n := fun o n ho ↦ by
    unfold NoWrap fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
    omega
  obtain ⟨-, v1, v2⟩ := frWords3 hv
  obtain ⟨sk, -, sl, -, -⟩ := stack_now hE hb
  have h8 : 8 ∣ 2 ^ a.laneVars := (by decide : 8 = 2 ^ 3) ▸ Nat.pow_dvd_pow 2 (by have := Z.mu.1; omega)
  have e8 : fr m0 960 + 8#64 = fr m0 968 := (fr_off 960 8).symm
  have e16 : fr m0 960 + 8#64 + 8#64 = fr m0 976 := by rw [e8]; exact (fr_off 968 8).symm
  have f1 : WordAt m.dmem (fr m0 960 + 8#64) 8 v.toNat := by rw [e8]; exact v1
  have f2 : WordAt m.dmem (fr m0 960 + 8#64 + 8#64) 8 (lanesOf a threads).length := by rw [e16, lanesOf_length]; exact v2
  have n3 : NoWrap (fr m0 960 + 8#64) 16 := by rw [e8]; exact nw 968 16 (by decide)
  refine ⟨⟨hc.2, hc.1, f1, f2, table_at hE hI htb hk tab57 (by decide +kernel)⟩, fun i hi ↦ ?_, ⟨nw 752 8 (by decide), nw 136 8 (by decide), n3, by rw [lanesOf_length]; exact hvw, hg⟩, h8, fun i hi ↦ ?_⟩
  · rw [lanesOf_length] at hi
    obtain ⟨g1, g2, g3⟩ := hL i hi
    rw [lane_len hi]
    refine ⟨?_, word_off g2, word_off g3, ?_⟩
    · unfold wtOf
      rw [lanesOf_get hi]
      exact g1
    · unfold laneOf
      rw [lanesOf_get hi]
      refine ks_lane sk (Nat.two_pow_pos _) ?_
      rw [sl]
      calc i * 2 ^ a.laneVars + 2 ^ a.laneVars = (i + 1) * 2 ^ a.laneVars := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hi
  · rw [lanesOf_length] at hi
    rw [lane_len hi]
    exact ⟨h8, Nat.le_refl _⟩

/-- **Where the job reads**: words of the frame, the lanes' vector, the stack, the table. -/
theorem lanes_rd {rest : List (BitVec 64 × Nat)} (hv : (v, 40 * a.nLanes) ∈ rest) (hs : Held rest a.stackBuf (8 * a.stack.length)) (sl : a.stack.length = a.nLanes * 2 ^ a.laneVars) {q : BitVec 64}
    (hq : (foldQ (at57 m0 a v b) (lanesOf a threads) (2 ^ a.laneVars)).Rd q) : ReadsIn m0 fr57 rest ro57 q := by
  rcases hq with hq | hq | hq | hq | ⟨i, hi, hq⟩ | hq
  · exact .inl ⟨(752, 8), by simp [fr57], hq⟩
  · exact .inl ⟨(136, 8), by simp [fr57], hq⟩
  · refine .inl ⟨(968, 16), by simp [fr57], ?_⟩
    rwa [show (at57 m0 a v b).lv + 8#64 = fr m0 968 from (fr_off 960 8).symm] at hq
  · rw [lanesOf_length] at hq
    exact .inr (.inl ⟨_, hv, hq⟩)
  · rw [lanesOf_length] at hi
    rw [lane_len hi] at hq
    have h1 : i * 2 ^ a.laneVars + 2 ^ a.laneVars ≤ a.stack.length := by
      rw [sl]
      calc i * 2 ^ a.laneVars + 2 ^ a.laneVars = (i + 1) * 2 ^ a.laneVars := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    have hq' : InRange a.stackBuf (8 * a.stack.length) q := part_range (o := 8 * (i * 2 ^ a.laneVars)) (by omega) hq
    refine .inr (.inl ?_)
    rcases hs with hs | ⟨c, hc, he, hn⟩
    · rw [hs] at hq'
      exact absurd hq' (Nat.not_lt_zero _)
    · exact ⟨c, hc, by rw [he]; exact Nat.lt_of_lt_of_le hq' hn⟩
  · exact .inr (.inr ⟨_, List.mem_cons_self, hq⟩)

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k kj threads : Nat} {w v : BitVec 64} {st s0 : MachineState}

theorem foldQ_tasks [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) : tasks (foldQ A es n) = (n + 512 - 1) / 512 := rfl

/-- **The held blocks at the cut**: the output, the lanes' vector, the lifted weight, the lanes' weights, the lanes, and what stays. -/
theorem fold_own {X Y : List (BitVec 64 × Nat)} {m : MachineData} (h : FoldBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m) (hX : X = blkAt m.dmem (fr m0 1680) 24 ++ laneBlocks m0 1168 m) (hY : Y = stayBlocks a m0.dmem ++ pb.blocks) :
    CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines ((reg m .r12, 24 * 2 ^ a.laneVars) :: ((v, 40 * a.nLanes) :: (w, 24 * 2 ^ a.laneVars) :: (X ++ Y))) m := by
  rw [hX, hY, ← app3]
  exact h.base.kept

/-- **The job is one of the body's**, from the cut on. -/
theorem fold_body (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS8 : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    {m1 m : MachineData} {own rest : List (BitVec 64 × Nat)} {b : BitVec 64} (h : AtFolding rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m1) (hb : b = reg m1 .r12)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m1) (hbm : (b, 24 * 2 ^ a.laneVars) ∈ own) (hvr : (v, 40 * a.nLanes) ∈ rest) (hstay : ∀ b ∈ stayBlocks a m0.dmem, b ∈ rest)
    (hne : ∀ c ∈ rest, c ∈ own ∧ c.1 ≠ b) {F' : Nat} (hF : F' ≤ S) (hL : Lead m0 F' tb m1 m) (hf : FrSame m0 recFrame frN [] m1.dmem m.dmem) :
    ProverAsm.Whir.Open.ChunkBody site57 m0 recFrame own ro57 (foldQ (at57 m0 a v b) (lanesOf a threads) (2 ^ a.laneVars)) m := by
  have hrf : recFrame = 7816 := rfl
  have Z := zero_sizes hE threads
  obtain ⟨-, sh, sl, -, -⟩ := stack_now hE h.base
  have hvw : NoWrap v (40 * a.nLanes) := (ProverAsm.Whir.Open.own_live hk (hne _ hvr).1).2.1
  have hg : ∀ q, InRange b (24 * 2 ^ a.laneVars) q → ¬ InRange (gotAddr "memset") 8 q := fun q hq hx ↦ by
    obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
    exact (hk.mine H (by omega) (.inr (.inr ⟨_, hbm, hq⟩))).2.2.1 "memset" (by simp [runtimeSyms]) j hj e
  have hn24 : 2 ^ a.laneVars ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) Z.mu.2.1
  have hsrc := lanes_src (b := b) H hS8 hE hI htb hk Z h.base h.vec.1 hvw h.laneVec h.closure hg
  have htl : tasks (foldQ (at57 m0 a v b) (lanesOf a threads) (2 ^ a.laneVars)) < 2 ^ 62 := by
    rw [foldQ_tasks]
    generalize 2 ^ a.laneVars = n at hn24
    omega
  have hro := (ro_of hE hI).sub (ts' := ro57) fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact table_ro tab57
  have c3 : FrWords m0 3136 [b.toNat, 512, 2 ^ a.laneVars] m1 := hb ▸ h.chain.1
  exact body_of (o1 := 288) (o2 := 400) (o3 := 752) (o4 := 3136) (Fr := fr57) (old := rest) H hk hro hS8 hbm rfl rfl h.chain.2.2 h.chain.2.1 c3 (foldQ_ok _ _ _) (Nat.succ_pos 511) (Nat.two_pow_pos _) htl (Nat.le_refl _) hsrc
    (fun q hq ↦ lanes_rd hvr (sh.mono fun b hb _ _ ↦ hstay b hb) sl hq) hne (by decide +kernel) hF hL hf

/-- The job's elements are the model's. -/
theorem fold_values {d d' : DataMem} {b : BitVec 64} (Z : ZeroSizes a threads) (sl : a.stack.length = a.nLanes * 2 ^ a.laneVars) (l64 : a.nLanes ≤ 64) (hbw : NoWrap b (24 * 2 ^ a.laneVars))
    (hnew : ∀ j < 2 ^ a.laneVars, ∀ i < 24, d'.get? (b + BitVec.ofNat 64 (24 * j + i)) = some ((foldQ (at57 m0 a v b) (lanesOf a threads) (2 ^ a.laneVars)).new d j i)) :
    EsAt d' b (ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)).toList := by
  have hws : (laneWeights a threads).size = 64 := by unfold laneWeights; rw [ProverAsm.Model.Whir.StackOpen.size_eqTable, Z.rs]; exact (by decide : (2 ^ 6 : Nat) = 64)
  have hsz : a.stack.toArray.size / 2 ^ a.laneVars = a.nLanes := by rw [List.size_toArray, sl, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hlw : (ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)).toList.length = 2 ^ a.laneVars := by
    rw [Array.length_toList]; exact (ProverAsm.Model.Whir.Induce.foldLanes_spec _ _ _).1
  refine es_of (by rw [hlw]; exact hbw) fun j hj i hi ↦ ?_
  rw [hlw] at hj
  refine (hnew j hj i hi).trans ?_
  have hN := foldLanes_new (at57 m0 a v b) a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads) d hj i
  rw [hsz, hws, Nat.min_eq_left l64] at hN
  refine congrArg some (Eq.trans ?_ (hN.trans ?_))
  · rfl
  · rw [getD_toL]

/-- **The next cut**, from what the job leaves. -/
theorem fold_end {m m' : MachineData} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {own rest : List (BitVec 64 × Nat)} (Z : ZeroSizes a threads) (hsh : TermsShape a.μ a.B.terms) (h : FoldBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m)
    (hrest : rest = (v, 40 * a.nLanes) :: (w, 24 * 2 ^ a.laneVars) :: ((blkAt m.dmem (fr m0 1680) 24 ++ laneBlocks m0 1168 m) ++ (stayBlocks a m0.dmem ++ pb.blocks))) (hown : own = (reg m .r12, 24 * 2 ^ a.laneVars) :: rest)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem rest recFrame σ2 l2 own (site57.frW.map fun x ↦ (x.1, x.1 + x.2)) m') (r12 : reg m' .r12 = reg m .r12) :
    FoldBase rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads w v m' := by
  have hcl : liftClear 1680 (site57.frW.map fun x ↦ (x.1, x.1 + x.2)) = true := by decide +kernel
  have hc9 : clear (site57.frW.map fun x ↦ (x.1, x.1 + x.2)) 960 24 = true := by decide +kernel
  have hc4 : clear (site57.frW.map fun x ↦ (x.1, x.1 + x.2)) 464 = true := by decide +kernel
  have hc8 : clear (site57.frW.map fun x ↦ (x.1, x.1 + x.2)) 88 = true := by decide +kernel
  have hwr : (w, 24 * 2 ^ a.laneVars) ∈ rest := hrest ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have mid : ∀ b ∈ blkAt m.dmem (fr m0 1680) 24 ++ laneBlocks m0 1168 m, b ∈ rest := fun b hb ↦ hrest ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  have h168' := (liftClear_parts hcl).2.2.2
  have e168 : blkAt m'.dmem (fr m0 1680) 24 = blkAt m.dmem (fr m0 1680) 24 := frBlk_same hM.frame h168' (by decide)
  obtain ⟨k1, k2⟩ := lanes_keep h.lanes h.rs hM (fun b hb ↦ mid b (List.mem_append_right _ hb)) hcl
  have hls : 24 * (a.B.terms.lift (lastRow a threads)).toList.length ≤ 24 * 2 ^ a.laneVars := by
    rw [Array.length_toList, size_lift _ _ (by rw [Z.terms.1, hsh.low]; exact Z.mu.1), Z.terms.1]
  exact {
    base := zero_keep h.base hM (by rw [hown, hrest, r12, e168, lanes_same hM hcl, app3]) (fun b hb ↦ hrest ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))) hcl
    more := more_keep h.more hM hcl
    lanes := k1
    rs := k2
    lifted := ⟨⟨hM.word h.lifted.ptr.1 hc4 (by decide), h.lifted.ptr.2⟩, hM.word h.lifted.size hc8 (by decide), (Eqs.ofOwn hM.same (.inr ⟨_, hwr, rfl, hls⟩)).es h.lifted.values⟩
    r12 := by rw [r12]; exact h.r12
    weights := vec_keep hM h.weights h168' (by decide) fun b hb ↦ mid b (List.mem_append_left _ hb)
    vec := ⟨words_keep hM h.vec.1 hc9 (by decide), h.vec.2⟩
  }

/-- **From directive 1930 to 2065.** -/
theorem folded_job (hp : Placed recCode k) (hpj : Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure0.code kj) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget)
    (hSd : ProverX64V3Clmul.Whir.FoldLanes.frame + rt.budget ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : AtFolding rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v st.data) (rax : reg st.data .rax = itAt tb) (hpc : st.pc = Host.addrOf (k + 1930)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2065) ∧ (∃ σ2 l2, AtFolded rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads w v st'.data) ∧ reg st'.data .rbp = BitVec.ofNat 64 (2 ^ a.laneVars) ∧ Reaches s0 st') st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨sk, sh, sl, l1, l64⟩ := stack_now hE h.base
  obtain ⟨z1, z2, -⟩ := Z.mu
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ a.laneVars = 512 * c := ⟨2 ^ (a.laneVars - 9), by rw [show (512 : Nat) = 2 ^ 9 from by decide, ← Nat.pow_add, show 9 + (a.laneVars - 9) = a.laneVars by omega]⟩
  have hn24 : 2 ^ a.laneVars ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) z2
  have hn0 : 0 < 2 ^ a.laneVars := Nat.two_pow_pos _
  -- The held blocks: the output, then the rest.
  obtain ⟨rest, hrest⟩ : ∃ rest, rest = (v, 40 * a.nLanes) :: (w, 24 * 2 ^ a.laneVars) :: ((blkAt st.data.dmem (fr m0 1680) 24 ++ laneBlocks m0 1168 st.data) ++ (stayBlocks a m0.dmem ++ pb.blocks)) := ⟨_, rfl⟩
  obtain ⟨own, hown⟩ : ∃ own, own = (reg st.data .r12, 24 * 2 ^ a.laneVars) :: rest := ⟨_, rfl⟩
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st.data := by rw [hown, hrest]; exact fold_own h.toFoldBase rfl rfl
  have hnd := own_nodup hk.own hk.la
  have hbm : (reg st.data .r12, 24 * 2 ^ a.laneVars) ∈ own := hown ▸ List.mem_cons_self
  have hsub : ∀ b ∈ rest, b ∈ own := fun b hb ↦ hown ▸ List.mem_cons_of_mem _ hb
  have hne : ∀ b ∈ rest, b ∈ own ∧ b.1 ≠ reg st.data .r12 := fun b hb ↦ ⟨hsub b hb, fun he ↦ by
    have := own_inj hk.own hk.la (hsub b hb) hbm he
    rw [hown] at hnd
    exact (List.nodup_cons.mp hnd).1 (this ▸ hb)⟩
  have hvr : (v, 40 * a.nLanes) ∈ rest := hrest ▸ List.mem_cons_self
  have hstay : ∀ b ∈ stayBlocks a m0.dmem, b ∈ rest := fun b hb ↦ hrest ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb)))
  -- The job.
  obtain ⟨J, hJ⟩ : ∃ J, J = foldQ (at57 m0 a v (reg st.data .r12)) (lanesOf a threads) (2 ^ a.laneVars) := ⟨_, rfl⟩
  have htasks : tasks J = (2 ^ a.laneVars + 512 - 1) / 512 := by rw [hJ, foldQ_tasks]
  have hbody : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → Lead m0 F' tb st.data m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → ProverAsm.Whir.Open.ChunkBody site57 m0 recFrame own ro57 J m := fun hF hL hf ↦
    hJ ▸ fold_body H hS8 hE hI htb h rfl hk hbm hvr hstay hne hF hL hf
  -- `IN_TASK` is set.
  have Ro := site_ro (sc := sc) hE hI vt57
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  have htg := h.base.tag
  have htl64 : wordOf m0.dmem a.data 8 < 2 ^ 64 := wordOf_lt _ _
  let x : Nat → BitVec 64 := fun i ↦ if i = 22 then BitVec.ofNat 64 (wordOf m0.dmem a.data 8) else BitVec.ofNat 64 (2 ^ a.laneVars)
  refine start_step H hAr hS8 hto hp hk (x := x) (ok := fun S' ↦ (S'.reg .r14 == some (.bin .shr .W64 (.bin .add .W64 (.var 21) (.lit 504)) (.lit 9)) && S'.reg .rbx == some (.var 22) && S'.reg .r12 == some (.reg .r12) && S'.reg .rbp == some (.var 21)) = true)
    (lim := [(2, 0, 1)]) wA57 rfl rfl rfl rfl rfl rfl (fun perf eff y hy ↦ ?_) (fun perf eff p hp' ↦ ?_) (fun p hp' ↦ .inr (List.mem_singleton.mp hp')) (by decide +kernel) (fun perf eff hTT hc ↦ two_threads' hTT hE.few.2.2 hc.1) hpc hr
    fun s1 S' perf eff hok hL hf rg _ hpc1 hr1 ↦ ?_
  · obtain rfl := List.mem_singleton.mp hy
    refine ⟨rfl, rfl, by decide, ?_⟩
    show FrWord m0 72 (BitVec.ofNat 64 (wordOf m0.dmem a.data 8)).toNat st.data
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl64]
    exact htg
  · simp only [atA57, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (rax.trans (ptr20 m0 tb perf eff _ st.data).symm)
    · exact .inr h.rbp
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨g14, gbx⟩, g12⟩, gbp⟩ := hok
  have q14 : reg s1.data .r14 = BitVec.ofNat 64 (tasks J) := by rw [htasks]; exact (rg .r14 g14).trans (tasks57 hc (by omega))
  have qbx : reg s1.data .rbx = BitVec.ofNat 64 (wordOf m0.dmem a.data 8) := rg .rbx gbx
  have hf' : FrSame m0 recFrame frN [] st.data.dmem s1.data.dmem := hf
  have hT0 : 0 < T := by
    obtain ⟨⟨_, _, -, -, -, -, t⟩, -⟩ := topo_readOk H hAr hk
    exact t
  refine job_go H hAr hp site57_ok rfl Ro ((ro_of hE hI).sub fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact table_ro tab57) hd hbud hS hT0 hmem (fun T cell ↦ hJ ▸ foldQ_run hpj hSd) hk hL hf'
    ⟨by decide, by decide, rfl, rfl⟩ (fun {m F'} hF _ hL' hf2 ↦ hbody hF hL' (by have := hf'.trans hf2; exact this)) (by rw [hJ]; exact Nat.succ_pos 511) (fun _ _ _ _ ↦ by rw [hJ]; rfl) q14 (AL := atB 2057 2062) (AX := atClr57) hpc1 hr1 (kr := [.r12, .rbx, .rbp]) ?_ (zs := []) wB57 rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inl rfl) (by decide +kernel) wE57 (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ (fun w hw ↦ List.mem_singleton.mp hw) (h.more (8, _) List.mem_cons_self) (by decide) (own2 := rest) hsub
    (fun x hx q hq ho ↦ (hne x hx).2 (by rw [ProverAsm.Whir.Open.own_eq hk (hsub x hx) hbm hq (by rw [hJ] at ho; exact ho)])) fun s2 σ2 l2 hM hnew _ hkr hpc2 hr2 ↦ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨by simp [calleeRegs], .sav 16, by simp [site57], rfl⟩
    · refine ⟨by simp [calleeRegs], .rel 72, by simp [site57], ?_⟩
      have w72 : FrWord m0 72 _ s1.data := hf'.frWord htg rfl (by decide)
      show BitVec.ofNat 64 (wordOf s1.data.dmem (fr m0 72) 8) = _
      rw [w72.2, qbx]
    · exact ⟨by simp [calleeRegs], .kept, by simp [site57], rfl⟩
  · intro p hp'
    exact .inl (List.mem_singleton.mp hp')
  have r12 : reg s2.data .r12 = reg st.data .r12 := (hkr .r12 (by simp)).trans (rg .r12 g12)
  have rbx : reg s2.data .rbx = BitVec.ofNat 64 (wordOf m0.dmem a.data 8) := (hkr .rbx (by simp)).trans qbx
  have hB := fold_end Z hsh h.toFoldBase hrest hown hM r12
  refine .done _ ⟨hpc2, ⟨σ2, l2, { toFoldBase := hB, rbx := by rw [rbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl64], poly := ?_ }⟩, (hkr .rbp (by simp)).trans (rg .rbp gbp), hr2⟩
  rw [r12]
  subst hJ
  exact fold_values Z sl l64 (ProverAsm.Whir.Open.own_live hk hbm).2.1 hnew

end

#guard_axioms folded_job

end

end ProverAsm.Whir.Rec.Zero
