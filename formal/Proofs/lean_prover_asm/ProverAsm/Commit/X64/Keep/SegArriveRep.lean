module

public import ProverAsm.Contract.Commit.Equiv
public import ProverAsm.Commit.X64.Keep.Hashed
public import ProverAsm.Commit.X64.Keep.PubHeap
public import ProverAsm.Commit.X64.Keep.PubSegs
public import ProverAsm.Commit.X64.Keep.SegArrive
public import ProverAsm.Heavy

/-!
# Memory after the first `lock xadd` represents the model's state after the arrival

One call of the sink has set its block's flag, and no other call takes a step before its first `lock xadd`. The claim
holds the block's task `claimed` in the model's state `s2`. The claim's next three steps are `cstep_start` (the block's
nodes at the cut), `cstep_node` (the climb) and `cstep_arrive` (the unit's counter). They give `s3`. This file proves
that the machine's memory after the `lock xadd` represents `s3` (`readPRep`).

- `keepRows_eq`: the rows' bytes that the sink's call has are the rows of the model's task.
- `samePRep_held`: a step of a task the claim holds keeps `samePRep`, if the machine's memory takes the same step
  (`memStep`). `samePRep_heldRun`: so do `n` steps (`heldRun`).
- `rep_heldRun`: `n` steps of `memStep` represent the builder after `n` of the claim's steps (`runAbsorb`).
- `claimed_step`: the claim's step of a block at its first step, on the configuration.
- `samePRep_arrive`: the conclusion for memories. The machine and the model start from different configurations: the
  one that memory represents at the call's entry, and the one of the run invariant. The proof does not relate the two.
  It takes the three steps on the memory after the swap, and compares bytes.
- `apreW_of_repP`: `absorb`'s precondition for each configuration that the entry's memory represents. The theorems of
  the swap give their configuration by an existential, without this fact.
- `swap_arrive_read`: the run from after the swap (`AfterSwap`) through the `lock xadd`, for a call of the sink.
- `pSegs_two_run`: the three steps are segment `2` of `pSegs`.

The anchor: `absorb`'s facts compare the nodes and the counters with its entry. They hold here because the run has no
other claim's steps. With such steps the anchor must change. This file does not treat that.

A block that is the whole level of the cut has no `lock xadd`: the second disjunct of `swap_arrive_read` (`absorb`'s
epilogue after `complete` returned) is this case. In the model the climb step then goes to the root and leaves the task
done (`cstep_node`), and the third step changes nothing (`cstep_done`). That memory at the epilogue represents this
state is not proved here.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The call's rows are the model's -/

/-- The bytes of the words from word `i` on. -/
theorem toBytes_drop : ∀ (l : List K) (i : Nat),
    (l.drop i).flatMap K.toBytes = (l.flatMap K.toBytes).drop (8 * i)
  | [], i => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    rw [List.drop_succ_cons, toBytes_drop l i, List.flatMap_cons, List.drop_append, length_toBytes,
      List.drop_eq_nil_of_le (as := x.toBytes) (by rw [length_toBytes]; omega), List.nil_append,
      show 8 * (i + 1) - 8 = 8 * i by omega]

/-- The bytes of the first `i` words. -/
theorem toBytes_take : ∀ (l : List K) (i : Nat),
    (l.take i).flatMap K.toBytes = (l.flatMap K.toBytes).take (8 * i)
  | [], i => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, toBytes_take l i, List.take_append,
      List.take_of_length_le (l := x.toBytes) (by rw [length_toBytes]; omega), length_toBytes,
      show 8 * (i + 1) - 8 = 8 * i by omega]

/-- The rows of `m` rows of `r` words, row by row. -/
theorem rowsOf_range {r : Nat} (hr : 0 < r) (m : Nat) (g : Nat → K) :
    ProverAsm.Contract.Commit.Merkle.rowsOf (8 * r) ((List.range (m * r)).map g) =
      (List.range m).map fun i ↦ ((List.range r).map fun l ↦ g (i * r + l)).flatMap K.toBytes := by
  have hl : (((List.range (m * r)).map g).flatMap K.toBytes).length / (8 * r) = m := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_map, List.length_range,
      Nat.mul_left_comm 8 m r, Nat.mul_div_cancel _ (by omega)]
  unfold ProverAsm.Contract.Commit.Merkle.rowsOf
  dsimp only
  rw [hl]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [Nat.mul_left_comm i 8 r, ← toBytes_drop, ← toBytes_take]
  refine congrArg (fun l : List K ↦ l.flatMap K.toBytes) (List.ext_getElem ?_ fun j h1 h2 ↦ ?_)
  · have := Nat.mul_le_mul_right r (show i + 1 ≤ m from hi)
    rw [Nat.succ_mul] at this
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  · simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

/-- **The model's codeword is the contract's** (`encodeBuf`, `codewordAt`). -/
theorem encodeBuf_codeword {κ R : Nat} (hN : κ + R ≤ 63) (msg : List K) (nL r q l : Nat) (hq : q < 2 ^ (κ + R)) :
    encodeBuf (ProverAsm.Model.Ntt.AdditiveNtt.standard (κ + R)) msg.toArray nL r κ R q l =
      codewordAt (κ + R) R (laneMsg msg nL r (2 ^ κ)) q l := by
  have hl : ∀ lane, laneMessage msg.toArray nL r κ lane = laneMsg msg nL r (2 ^ κ) lane := fun lane ↦ by
    unfold laneMessage laneMsg
    refine congrArg Array.ofFn (funext fun v ↦ ?_)
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [ProverAsm.Contract.Commit.Equiv.codewordAt_eq (κ + R) R (by omega) hN _ q l hq, Nat.add_sub_cancel]
  simp only [encodeBuf, ProverAsm.Model.Ntt.transformFrom, hl, Nat.add_sub_cancel]

/-- **The rows of block `t` of the codeword that the sink's call has are those of the model's task `t`.** -/
theorem keepRows_eq [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {t : Nat}
    (ht : t < 2 ^ (codeLogOf m0 - keepLog T m0)) :
    ProverAsm.Contract.Commit.Merkle.rowsOf (8 * rwOf m0) (keepBlk T m0 msg (t * 2 ^ keepLog T m0)) =
      keepRows msg m0 (keepLog T m0) t := by
  obtain ⟨-, h57, -, h8, -⟩ := plan_vals h
  have hk : keepLog T m0 ≤ codeLogOf m0 := keepLog_le
  have hlen : proveCommitLoc.msgLen m0 = msg.length := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlen, -⟩ := h
    exact hlen
  have hnl : msg.toArray.size >>> (proveCommitLoc.logN m0 - 6) = nLanesOf m0 := by
    rw [nLanesOf, hlen, List.size_toArray, Nat.shiftRight_eq_div_pow]
  have hrw : ProverAsm.Model.Merkle.rowWordsOf (nLanesOf m0) = rwOf m0 := rfl
  have hκ : codeLogOf m0 - proveCommitLoc.rate m0 = proveCommitLoc.logN m0 - 6 := by
    unfold codeLogOf; omega
  unfold keepBlk blockRows
  rw [rowsOf_range (r := rwOf m0) (by omega)]
  unfold keepRows commitRows
  rw [hnl, hrw]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  refine congrArg (fun l : List K ↦ l.flatMap K.toBytes) (List.map_congr_left fun l hl ↦ ?_)
  rw [List.mem_range] at hl
  have e1 : (i * rwOf m0 + l) / rwOf m0 = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero]
  have e2 : (i * rwOf m0 + l) % rwOf m0 = l := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  have hq : t * 2 ^ keepLog T m0 + i < 2 ^ codeLogOf m0 := by
    have := Nat.mul_le_mul_right (2 ^ keepLog T m0) (show t + 1 ≤ _ from ht)
    rw [← Nat.pow_add, Nat.sub_add_cancel hk, Nat.succ_mul] at this
    omega
  simp only [e1, e2, hκ]
  exact (encodeBuf_codeword (κ := proveCommitLoc.logN m0 - 6) (R := proveCommitLoc.rate m0)
    (Nat.le_trans h57 (by decide)) msg (nLanesOf m0) (rwOf m0) _ l hq).symm

/-! ## The model's steps of a task the claim holds -/

/-- **`n` steps on memory of a task at `pc`** (`memStep`), and the place after them. -/
noncomputable def heldRun (cx : Ctx) (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) :
    Nat → AbsorbPc → DataMem → DataMem × AbsorbPc
  | 0, pc, d => (d, pc)
  | n + 1, pc, d => heldRun cx base uptr N cut n (memStep cx base uptr N cut pc d).2
      (memStep cx base uptr N cut pc d).1

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}

/-- The steps on memories that agree on `X`, which holds the nodes and the counters: the same place, and memories that
agree on `X`. -/
theorem heldRun_agree {X : BitVec 64 → Prop} (hXb : ∀ q, InBuilder base uptr N cut q → X q) :
    ∀ (n : Nat) (pc : AbsorbPc) {d d' : DataMem}, (∀ q, X q → d.get? q = d'.get? q) →
      (heldRun cx base uptr N cut n pc d).2 = (heldRun cx base uptr N cut n pc d').2 ∧
        ∀ q, X q → (heldRun cx base uptr N cut n pc d).1.get? q = (heldRun cx base uptr N cut n pc d').1.get? q
  | 0, _, _, _, h => ⟨rfl, h⟩
  | n + 1, pc, d, d', h => by
    obtain ⟨e, h1⟩ := memStep_agree (cx := cx) hXb pc h
    have h2 := heldRun_agree hXb n (memStep cx base uptr N cut pc d).2 h1
    show (heldRun cx base uptr N cut n (memStep cx base uptr N cut pc d).2 (memStep cx base uptr N cut pc d).1).2 =
        (heldRun cx base uptr N cut n (memStep cx base uptr N cut pc d').2 (memStep cx base uptr N cut pc d').1).2 ∧
      ∀ q, X q →
        (heldRun cx base uptr N cut n (memStep cx base uptr N cut pc d).2
          (memStep cx base uptr N cut pc d).1).1.get? q =
        (heldRun cx base uptr N cut n (memStep cx base uptr N cut pc d').2
          (memStep cx base uptr N cut pc d').1).1.get? q
    rw [← e]
    exact h2

/-- The steps write only nodes and counters. -/
theorem heldRun_get : ∀ (n : Nat) (pc : AbsorbPc) (d : DataMem) {q : BitVec 64}, ¬ InBuilder base uptr N cut q →
    (heldRun cx base uptr N cut n pc d).1.get? q = d.get? q
  | 0, _, _, _, _ => rfl
  | n + 1, pc, d, _, hq => (heldRun_get n (memStep cx base uptr N cut pc d).2 (memStep cx base uptr N cut pc d).1
      hq).trans (memStep_get pc d hq)

/-- **A claim's step of one of its blocks keeps the run invariant of its window.** -/
theorem mqP_cstep (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) {s : DataMem × (Claim → MLoc)}
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    MQP cx p base units uptr N cut lh tabs Arena Free first0 wt
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) := by
  have hf : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t ∈
      pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by decide, rfl⟩)⟩
  obtain ⟨hi', t', ht', d1, y, y', -, hout, hR', h1', hy⟩ := mqP_next hL (free_of_inv hQ.1) hfa hf hQ
  have hin : t' / wt = first0 / wt := by
    obtain ⟨i, -, hi2, rfl⟩ := mem_claimBlocks ht'
    exact div_window hw0 hw (by omega) (by omega)
  refine ⟨hi', d1, y', hR', fun β hβ ↦ ?_, h1'⟩
  rw [hy β fun e ↦ hβ (by rw [e]; exact hin)]
  exact hout β hβ

/-- **A step of a task the claim holds.** Memory `M` represents `s`, in which the claim `c` holds its task `t` at `pc`.
Then `M` after `pc`'s step on memory represents the state after the claim's step, and the claim holds the task at the
place that this step on `M` gives. -/
theorem samePRep_held (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) {M : DataMem}
    {s : DataMem × (Claim → MLoc)}
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) {pc : AbsorbPc} (hs : s.2 c t = some pc) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
        (merkleHeap p) (memStep cx base uptr N cut pc M).1
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) ∧
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 c t =
        some (memStep cx base uptr N cut pc M).2 := by
  obtain ⟨hQ, d, hd, hO, ha⟩ := h
  have hF := free_of_inv hQ.1
  have hQ' := mqP_cstep hL hfa hw0 hw hc hcw hQ
  -- the flags of the model's memory and of its renaming are the tree's
  have hg : MerkleInst.Good cx p Arena d := fun hod ↦ by
    obtain ⟨-, d1, y, hR, -⟩ := hQ
    have hl := len_of_onceP hL hR (hd.once_iff.mp hod)
    exact ⟨(hd.flagsIn hod).mpr hl.1, hd.len_eq.trans hl.2⟩
  obtain ⟨e2, hS, -⟩ := memStep_same hL hF pc hd hg
  obtain ⟨e1, hA⟩ := memStep_agree (cx := cx) (X := merkleJ p base units uptr N cut tabs)
    (fun q hq ↦ merkleJ_builder hq) pc fun q hq ↦ ha q (.inl hq)
  -- the claim's step is the step on memory
  have he : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (s.1, s.2 c) =
      ((memStep cx base uptr N cut pc s.1).1, setAt (s.2 c) t (some (memStep cx base uptr N cut pc s.1).2)) :=
    cstep_held (s := (s.1, s.2 c)) hs
  have he1 : (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).1 =
      (memStep cx base uptr N cut pc s.1).1 := congrArg Prod.fst he
  have he2 : (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 c t =
      some (memStep cx base uptr N cut pc s.1).2 := by
    show (if c = c then (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (s.1, s.2 c)).2 else s.2 c) t = _
    rw [ite_eq_left rfl, he]
    exact setAt_same _ _ _
  refine ⟨⟨hQ', (memStep cx base uptr N cut pc d).1, by rw [he1]; exact hS, hO, fun q hb ↦ ?_⟩, by
    rw [he2, e1, e2]⟩
  rcases hb with hj | hh
  · exact hA q hj
  by_cases hb : InBuilder base uptr N cut q
  · exact hA q (merkleJ_builder hb)
  rw [memStep_get pc M hb, memStep_get pc d hb]
  have hH : merkleHeap p (memStep cx base uptr N cut pc M).1 = merkleHeap p M :=
    merkleHeap_hdr _ _ fun q ⟨i, hi, e⟩ ↦ by rw [e]; exact memStep_hdr hL pc M i hi
  rw [hH] at hh
  exact ha q (.inr hh)

/-- **`n` steps of a task the claim holds** (`samePRep_held`). -/
theorem samePRep_heldRun (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) :
    ∀ (n : Nat) {pc : AbsorbPc} {M : DataMem} {s : DataMem × (Claim → MLoc)},
      samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
        (merkleHeap p) M s → s.2 c t = some pc →
      samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
        (merkleHeap p) (heldRun cx base uptr N cut n pc M).1
        (runSteps (List.replicate n (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t))) s)
  | 0, _, _, _, h, _ => h
  | n + 1, _, _, _, h, hs => by
    obtain ⟨h1, h2⟩ := samePRep_held hL hfa hw0 hw hc hcw h hs
    exact samePRep_heldRun hL hfa hw0 hw hc hcw n h1 h2

/-- **`n` steps on memory represent the builder after `n` steps of the claim** (`runAbsorb`), from a memory that
represents `x`, a claim that holds the task `t` at `pc`, and no other claim that holds it. -/
theorem rep_heldRun {d0 : DataMem} {first : Nat} {c : Claim} {t : Nat} (hL : Layout p base uptr N cut Arena Free) :
    ∀ (n : Nat) {pc : AbsorbPc} {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf},
      Rep cx p base uptr N cut d0 Arena Free first (d, ls) x → ls c t = some pc →
      (∀ c', c' ≠ c → ls c' t = none) → ∃ (ls' : Claim → MLoc) (x' : MerkleConf),
        Rep cx p base uptr N cut d0 Arena Free first ((heldRun cx base uptr N cut n pc d).1, ls') x' ∧
          x'.1 = (runAbsorb cx.π n pc x.1).1
  | 0, _, _, ls, x, hR, _, _ => ⟨ls, x, hR, rfl⟩
  | n + 1, pc, d, ls, x, hR, hc, hfree => by
    have hR' := sim_some (fa := fun _ ↦ 0#64) hL hR hc hfree
    have hx : x.2 t = pc := (hR.2.2.2.2.1.1 c t pc hc).2.1
    have e : liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ 0#64) c t) (d, ls) =
        ((memStep cx base uptr N cut pc d).1,
          fun c' ↦ if c' = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c') := by
      simp [liftStep, cstep, hc]
    rw [e] at hR'
    -- the place after the step on memory is the model's
    have hl := (hR'.2.2.2.2.1.1 c t (memStep cx base uptr N cut pc d).2 (by simp [setAt])).2.1
    have e3 : (memStep cx base uptr N cut pc d).2 = (absorbStep cx.π pc x.1).2 := by
      rw [← hl, ← hx]
      show upd x.2 t (absorbStep cx.π (x.2 t) x.1).2 t = _
      exact ite_eq_left rfl
    have e4 : (cx.advStep t x).1 = (absorbStep cx.π pc x.1).1 := by rw [← hx]; rfl
    have hc1 : (if c = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c) t =
        some (memStep cx base uptr N cut pc d).2 := by
      rw [ite_eq_left rfl]; unfold setAt; exact ite_eq_left rfl
    have hf1 : ∀ c', c' ≠ c →
        (if c' = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c') t = none :=
      fun c' h ↦ by rw [ite_eq_right h]; exact hfree c' h
    obtain ⟨ls', x', h1, h2⟩ := rep_heldRun hL n (pc := (memStep cx base uptr N cut pc d).2) hR' hc1 hf1
    refine ⟨ls', x', h1, h2.trans ?_⟩
    show (runAbsorb cx.π n (memStep cx base uptr N cut pc d).2 (cx.advStep t x).1).1 =
      (runAbsorb cx.π n (absorbStep cx.π pc x.1).2 (absorbStep cx.π pc x.1).1).1
    rw [e3, e4]

/-- **The claim's step of a block at its first step**, from memory that represents `x`, or the flags allocated and no
block begun: memory represents `x` with the block claimed, the claim holds the block, and no other claim does. -/
theorem claimed_step {d0 : DataMem} {first : Nat} {c : Claim} {t : Nat} (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (ht : t ∈ Ctx.claimBlocks first c)
    {m : DataMem × (Claim → MLoc)} {x : MerkleConf} (hR : RepP cx p base uptr N cut d0 Arena Free first m x)
    (hst : AtStart (x.2 t)) :
    Rep cx p base uptr N cut d0 Arena Free first
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m)
        (x.1, upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) ∧
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m).2 c t =
        some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) ∧
      ∀ c', c' ≠ c → (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m).2 c' t = none := by
  have hlt := lt_of_atStartP hR hst
  obtain ⟨hloc, B0, C, B, φ, hrun⟩ := repP_run hR
  have hnone : ∀ c', m.2 c' t = none := fun c' ↦ by
    cases hcv : m.2 c' t with
    | none => rfl
    | some pc =>
      obtain ⟨-, hx, hn⟩ := hloc.1 c' t pc hcv
      exact absurd (hx ▸ hst) hn
  have hadv := Ctx.advStep_start (fresh_of_run hrun hlt hst)
  have h1 : Rep cx p base uptr N cut d0 Arena Free first
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m) (cx.advStep t x) := by
    rcases hR with hR | hP
    · exact simulates (d0 := d0) (first := first) hL (fa := fun _ ↦ a) (fun _ ↦ hfa) c t ht m.1 m.2 x hR
        fun c' _ hh ↦ by simp [held, hnone c'] at hh
    · exact pub_cstep hL hF ht hlt hP
  rw [hadv] at h1
  have hfree : ∀ c', c' ≠ c → (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m).2 c' t = none :=
    fun c' hc' ↦ by
      show (if c' = c then (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (m.1, m.2 c)).2 else m.2 c') t = none
      rw [ite_eq_right hc']
      exact hnone c'
  refine ⟨h1, ?_, hfree⟩
  have e : upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) t = .claimed (t * 2 ^ cx.sh.b) (cx.rows t) :=
    ite_eq_left rfl
  cases hh : (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m).2 c t with
  | none =>
    have hall : ∀ c', (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m).2 c' t = none := fun c' ↦ by
      by_cases hc' : c' = c
      · rw [hc']; exact hh
      · exact hfree c' hc'
    rcases h1.2.2.2.2.1.2 t hall with ⟨f, r, h⟩ | h
    · have h := e.symm.trans h
      cases h
    · have h := e.symm.trans h
      cases h
  | some pc =>
    obtain ⟨-, hx2, -⟩ := h1.2.2.2.2.1.1 c t pc hh
    exact congrArg some (hx2.symm.trans e)

/-- Memory that agrees with `d` on the nodes and the counters represents the builder that `d` represents. -/
theorem repMem_congr {d0 d d' : DataMem} {st : Builder} (h : RepMem base uptr N cut d0 d st)
    (hk : ∀ q, InBuilder base uptr N cut q → d'.get? q = d.get? q) : RepMem base uptr N cut d0 d' st :=
  ⟨h.numLeaves_eq, h.cut_eq,
    fun j i hin k hk' ↦ (hk _ (.inl ⟨j, i, hin, ProverAsm.Runtime.inRange_add hk'⟩)).trans (h.nodes_eq j i hin k hk'),
    fun j u hin k hk' ↦ (hk _ (.inr ⟨j, u, hin, ProverAsm.Runtime.inRange_add hk'⟩)).trans (h.units_eq j u hin k hk')⟩

/-- **The memory at a call's entry represents the builder**, the flags' allocation apart or not. -/
theorem repMem_of_repP {d0 d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hL : Layout p base uptr N cut Arena Free) (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hR : RepP cx p base uptr N cut d0 Arena Free 0 (d, ls) x) : RepMem base uptr N cut d0 d x.1 := by
  rcases hR with hR | hP
  · exact hR.1
  obtain ⟨D, ls', pcs, hR, -, -, -, -, hs⟩ := pub_flagged hL hI hP
  exact repMem_congr hR.1 fun q hq ↦ (hs q fun ha ↦ hL.arena q ha hq).symm

/-! ## The claimed block's three steps -/

/-- **Memory after the claimed block's first three steps represents the model's state after them.**

- In the model: from `s1`, in which the task `t` is at its first step (`hRy`, `hy`), the claim `c` claims the block. The
  memory `M2` represents the state after it (`h2`).
- At the call's entry, memory `Me` represents the configuration `x`, in which the task is at its first step too. `M2`
  has the nodes and the counters of `Me` (`hMe`).
- `M3` represents the builder of `x` after three steps of the claimed block (`hr3`), and is as `M2` on the other bytes
  of the job and its heap (`hk3`).

Then `M3` represents the model's state after three more steps of the claim. -/
theorem samePRep_arrive (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt)
    {s1 : DataMem × (Claim → MLoc)} {d1 : DataMem} {y : MerkleConf}
    (hRy : RepP cx p base uptr N cut d1 Arena Free first0 s1 y) (hy : AtStart (y.2 t)) {M2 : DataMem}
    (h2 : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M2 (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s1))
    {d0 Me : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hRx : RepP cx p base uptr N cut d0 Arena Free 0 (Me, ls) x) (hx : AtStart (x.2 t))
    (hrx : RepMem base uptr N cut d0 Me x.1)
    (hMe : ∀ q, InBuilder base uptr N cut q → M2.get? q = Me.get? q) {M3 : DataMem}
    (hr3 : RepMem base uptr N cut d0 M3 (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1)
    (hk3 : ∀ q, JobByte (merkleJ p base units uptr N cut tabs) (merkleHeap p) M2 q → ¬ InBuilder base uptr N cut q →
      M3.get? q = M2.get? q) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M3 (runSteps (List.replicate 3 (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t)))
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s1)) := by
  have hF := free_of_inv h2.1.1
  obtain ⟨-, hs, -⟩ := claimed_step hL hF hfa hc hRy hy
  have h3 := samePRep_heldRun hL hfa hw0 hw hc hcw 3 h2 hs
  -- the claim step at the entry's configuration
  obtain ⟨E, hE, hEs, hEf⟩ : ∃ E : DataMem × (Claim → MLoc), Rep cx p base uptr N cut d0 Arena Free 0 E
        (x.1, upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) ∧
      E.2 (blockClaim t) t = some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) ∧
      ∀ c', c' ≠ blockClaim t → E.2 c' t = none :=
    ⟨_, claimed_step (c := blockClaim t) (first := 0) hL hF hfa
      (by rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _) hRx hx⟩
  have hEr : RepMem base uptr N cut d0 E.1 x.1 := hE.1
  have hag : ∀ q, InBuilder base uptr N cut q → E.1.get? q = M2.get? q := fun q hq ↦
    (hEr.builder_eq hrx hq).trans (hMe q hq).symm
  -- the three steps from there
  obtain ⟨ls2, x2, hR2, e2⟩ := rep_heldRun (c := blockClaim t) hL 3 (d := E.1) (ls := E.2) hE hEs hEf
  have h5 : RepMem base uptr N cut d0
      (heldRun cx base uptr N cut 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) E.1).1
      (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := by
    have e2 : x2.1 = (runAbsorb cx.π 3 (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) x.1).1 := e2
    rw [← e2]; exact hR2.1
  have hH : merkleHeap p M3 = merkleHeap p M2 := merkleHeap_hdr _ _ fun q ⟨i, hi, e⟩ ↦
    hk3 q (.inl (merkleJ_hdr ⟨i, hi, e⟩)) (by rw [e]; exact (hL.hdr i hi).1)
  refine samePRep_frame (fun i hi ↦ merkleJ_hdr ⟨i, hi, rfl⟩) h3 fun q hq ↦ ?_
  by_cases hb : InBuilder base uptr N cut q
  · exact (hr3.builder_eq h5 hb).trans
      ((heldRun_agree (X := InBuilder base uptr N cut) (fun _ h ↦ h) 3 _ hag).2 q hb)
  · have hq2 : JobByte (merkleJ p base units uptr N cut tabs) (merkleHeap p) M2 q := by
      unfold JobByte at hq ⊢; rwa [hH] at hq
    exact (hk3 q hq2 hb).trans (heldRun_get 3 _ _ hb).symm

end

/-- **Segment `2` of a block is these three steps** of the claim. -/
theorem pSegs_two_run (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat)
    (s : DataMem × (Claim → MLoc)) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 2 []).map (liftStep c)) s =
      runSteps (List.replicate 3 (liftStep c (cstep cx p base uptr N cut Arena fa c (first0 + i)))) s :=
  (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s)
    (pSegs_succ cx p base uptr N cut Arena fa first0 c i 1)).trans rfl

/-! ## A call of the sink -/

/-- `absorb`'s precondition for another builder with the same leaves, cut and hasher that memory holds. -/
theorem apreW_builder [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ : RtState} {st st' : Builder}
    {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat}
    {xs : List K} {m : MachineData} (h : AbsorbPreW rt S lanes σ st np up ups fp done first xs m)
    (hB : BuilderAt m.dmem (reg m .rdi) lanes st' np up ups fp) (hn : st'.numLeaves = st.numLeaves)
    (hc : st'.cut = st.cut) (hl : st'.leaves = st.leaves) :
    AbsorbPreW rt S lanes σ st' np up ups fp done first xs m := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  have hr : builderRegions (reg m .rdi) np up ups fp st' = builderRegions (reg m .rdi) np up ups fp st :=
    Absorb.builderRegions_congr (reg m .rdi) np up ups fp hn hc
  refine ⟨h1, h2, h3, hB, h5, ?_, by rw [hl]; exact h7, by rw [hr]; exact h8, h9, by rw [hn]; exact h10, h11, h12, h13,
    h14, h15, by rw [hr]; exact h16, h17⟩
  unfold Absorb.FlagsAtW at h6 ⊢
  rw [hn, hc]
  exact h6

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64}

/-- **`absorb`'s precondition for each configuration `x` that the memory at the call's entry represents**, from the
premises of `claim_swap_readH`. `apreW_of_sinkCallP` gives it for some configuration. The precondition reads of the
builder only what memory holds, and its leaves, cut and hasher, which are the tree's in each configuration. -/
theorem apreW_of_repP {lanes : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hR : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) (hcx : KeepCtx cx T lanes m0 msg) {σ σ₀ : RtState}
    {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) σ k first xs m)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) xs σ₀ m m.dmem) {d0 : DataMem} {x : MerkleConf}
    (hRep : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x) :
    ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
      (flagsDone (frameAt m0 1344) m.dmem) first xs m1 := by
  have hpre' := sinkCallPre_sees (sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre)
    (sinkSees_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hsees)
  have hI := claimImage_of_readP h hR hpre' (live_of_sees hsees)
  obtain ⟨d1, y, hRy, -, hA⟩ := apreW_of_sinkCallP h hS hps hcx hpre' hI
  have hL := layout_of_pin h hS hps
  have hups := ups_of_pin hps
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin)
      (keepFree T sc) m.dmem := hpre'.2.2.2.2.2.1
  obtain ⟨-, B0, C, B, φ, hrun⟩ := repP_run hRep
  obtain ⟨-, B0', C', B', φ', hrun'⟩ := repP_run hRy
  have hB : BuilderAt m.dmem (frameAt m0 1344) cx.sh.lanes x.1 pin.np pin.up pin.ups
      (flagsOf (frameAt m0 1344) m.dmem) := by
    have hu : ∀ j u, InUnits (2 ^ codeLogOf m0) j u → x.1.units j u < 2 ^ 64 := fun j u _ ↦
      units_lt_of_run hrun j u
    rcases hRep with hr | hp
    · exact builderAt_of_rep hL hInv hr hcx.hlh hups.1 hups.2 hu
    · exact builderAt_of_pub hL hInv hp hcx.hlh hups.1 hups.2 hu
  intro m1 ht
  have hp1 : reg m1 .rdi = frameAt m0 1344 := by
    rw [ht.2.2.1, show reg m .rdi = frameAt m0 296 from hpre'.2.1]; exact hI.env
  refine apreW_builder (hA m1 ht) ?_ (hrun.inv.numLeaves.trans hrun'.inv.numLeaves.symm)
    (hrun.inv.cut.trans hrun'.inv.cut.symm) (hrun.inv.leaves.trans hrun'.inv.leaves.symm)
  rw [ht.1, hp1, ← hcx.hl]
  exact hB

/-- **One sink call from after its claim's `xchgb` through `complete`'s first `lock xadd`.** The premises are those of
`claim_swap_readH`, its conclusions at the swap (`hRep`, `hst`, `hsw`, `h2`), the claim's ownership of the block
(`claim_owns_read` gives `hc` and `hcw`), and those of `cS_to_xaddIn` on the callees' contracts and stacks. `s1` is the
model's state after the allocation, and `s2` the one after the claim's step.

From the state `s'` after the swap, with no step of another call, the machine gets to a stop, to `absorb`'s epilogue
after `complete` returned, or to the `lock xadd`, each step within `Rd` and `Wr`. At the `lock xadd` it is at an atomic
access to the counter of the unit that the block's group arrives at. One machine step then gives:

- the boundary `XAt` of the call of `complete`, at the model's builder and place;
- memory that represents the model's state after three more steps of the claim. -/
theorem swap_arrive_read {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) {w : Nat}
    {σ σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) σ k first xs m)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) xs σ₀ m m.dmem)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc 4 m0 pin w m.dmem s0) {c : Claim}
    (hc : first / 2 ^ cx.sh.b ∈ Ctx.claimBlocks (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c)
    (hcw : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b)) {d0 : DataMem} {x : MerkleConf}
    (hRep : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0
      (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x)
    (hst : AtStart (x.2 (first / 2 ^ cx.sh.b))) {A : BitVec 64} {s s' : MachineState}
    (hsw : AfterSwap rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
      (flagsDone (frameAt m0 1344) m.dmem) first xs ka m A s s')
    (h2 : readPRep cx σ0 T sc 4 m0 pin w s'.data.dmem
      (liftStep c (cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) c (first / 2 ^ cx.sh.b))
        (liftStep c (pstep cx (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (first / 2 ^ cx.sh.b)) s0)))
    {rt' : Runtime} (hfsz : Absorb.fsz ≤ Ss) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ m1, Sink.Tail m m1 → ∀ q, segRd Ss m1 x.1 pin.np pin.up pin.ups first xs q → Rd q)
    (hWr : ∀ m1, Sink.Tail m m1 → ∀ q, segWr Ss m1 x.1 pin.np q → Wr q) :
    let p := frameAt m0 1344
    let t := first / 2 ^ cx.sh.b
    let step := cstep cx p pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) c t
    let s1 := liftStep c (pstep cx p (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) t) s0
    let s2 := liftStep c step s1
    let s3 := runSteps (List.replicate 3 (liftStep c step)) s2
    let n := (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut
    let F := first >>> x.1.cut
    let L := x.1.cut + Builder.climbHeight 4 n
    let r := runAbsorb keccakF1600 2 (.node 64 x.1.cut F n) (Absorb.hashedSt x.1 first xs)
    ∃ m1, Sink.Tail m m1 ∧
      let Ret := fun s : MachineState ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss
        (Xa m1 x.1 pin.np pin.up pin.ups (flagsOf p m.dmem)) Absorb.cC
        (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups (flagsOf p m.dmem))
          (Xn m1 x.1 pin.np pin.up pin.ups) x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first
          xs) g' s (rtRel σ₀.own)
      Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ Ret s ∨
        ∃ C : Complete.Call, XaddCall kq Sc S0 m1 x.1 pin.np pin.up pin.ups first xs Ret C s ∧
          AtomicAt Host.exe [(unitAddr (fun j => pin.ups.getD j 0) L
            ((F >>> Builder.climbHeight 4 n) / min unitNodes ((2 ^ codeLogOf m0) >>> L)), 8)] s ∧
          step1 Host.exe s fun s'' ↦ XAt kq C r.1 r.2 s'' ∧ readPRep cx σ0 T sc 4 m0 pin w s''.data.dmem s3) s' := by
  intro p t step s1 s2 s3 n F L r
  obtain ⟨⟨m1, ht, g, hX⟩, -⟩ := hsw
  have hA := apreW_of_repP h hS hR hps hcx hpre hsees hRep m1 ht
  have hL := layout_of_pin h hS hps
  have hups := ups_of_pin hps
  obtain ⟨-, hrdi, -, -, -, hInv, hP, -, hfit, -, -, hsJ, -⟩ := id hpre
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (builder0 4 m0).leaves (readTabs m0) (keepArena σ0 T sc 4 m0 pin)
      (keepFree T sc) m.dmem := hInv
  have hfit : MerkleFits (frameAt m0 1344) k first xs.length m.dmem := hfit
  have hP : MerklePreP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepBlk T m0 msg) first xs
      m.dmem := hP
  have hxs : xs = keepBlk T m0 msg first := hP.1
  obtain ⟨h0, hlen⟩ := rowBlock_readP h hcx hRep hxs
  obtain ⟨-, B0, C0, B, φ, hrun⟩ := repP_run hRep
  have hlt := lt_of_atStartP hRep hst
  have hlv : x.1.leaves = (builder0 4 m0).leaves := hrun.inv.leaves.trans hcx.hlh
  have hrb : x.1.leaves.rowBytes = 8 * rwOf m0 := by rw [hlv]; rfl
  -- the block's first row is the task's
  have hfst : first / 2 ^ cx.sh.b * 2 ^ cx.sh.b = first := by
    obtain ⟨h8, hdvd, -⟩ := hfit
    rw [inv_rows hInv, ← hlv] at h8
    have hk2 : 2 ^ k = 2 ^ cx.sh.b := Nat.eq_of_mul_eq_mul_right h0 (h8.symm.trans hlen)
    rw [hk2] at hdvd
    exact Nat.div_mul_cancel hdvd
  -- the call's rows are the task's
  have hrows : ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs = cx.rows (first / 2 ^ cx.sh.b) := by
    have e := keepRows_eq (T := T) h (t := first / 2 ^ cx.sh.b) (by rw [← hcx.hh, ← hcx.hb]; exact hlt)
    rw [← hcx.hb, hfst] at e
    rw [hcx.hrows, ← hcx.hb, ← e, hrb, hxs]
  have hstx : x.2 (first / 2 ^ cx.sh.b) =
      .start first (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs) := by
    rw [hrows]
    exact (fresh_of_run hrun hlt hst).trans (by rw [hfst])
  have hC : Absorb.HashedOk x.1 first xs := hashedOk_of_start hrun hcx.hπ hstx
  have hrx := repMem_of_repP hL hInv hRep
  -- the model's state before the claim step has the block at its first step
  obtain ⟨d1, y, hRy, hy⟩ := samePRep_startP hL hfa hM hP c (first / 2 ^ cx.sh.b)
  -- the machine's facts at the call of `absorb`
  have hp1 : reg m1 .rdi = frameAt m0 1344 := by
    have hpre' := sinkCallPre_sees (sinkCallPre_sub (readHeap_sub (lanes := 4) (m0 := m0) (pin := pin)) hpre)
      (sinkSees_sub (readHeap_sub (lanes := 4) (m0 := m0) (pin := pin)) hsees)
    have hI := claimImage_of_readP h hR hpre' (live_of_sees hsees)
    rw [ht.2.2.1, show reg m .rdi = frameAt m0 296 from hrdi]; exact hI.env
  have hsr : ∀ q, scratchRet m1 Ss q → scratchRet m Ss q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hrx1 : RepMem pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 m1.dmem x.1 := by
    rw [ht.1]; exact hrx
  have hrun1 := cXs_to_arrive (rt' := rt') (Rd := Rd) (Wr := Wr) hpa hpq hA hC hfsz hbl hleaf hSl hSc hb hHM hS0
    (hRd m1 ht) (hWr m1 ht) hrx1 hups.2 hX
  refine ⟨m1, ht, Eventually.monoR hrun1 fun s3' hs ↦ ?_⟩
  rcases hs with hs | hs | ⟨C, hxC, hxn, hheap, hat, hstep⟩
  · exact .inl hs
  · exact .inr (.inl hs)
  refine .inr (.inr ⟨C, hxC, hat, step1_mono hstep fun s4 ⟨q1, q2, q3⟩ ↦ ⟨q1, ?_⟩⟩)
  rw [hp1] at hheap
  -- the nodes and the counters are as at the entry
  have hMe : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
      s'.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    obtain ⟨b, hbm, hin⟩ := inBuilder_common hInv ⟨_, rfl⟩ hrx.numLeaves_eq hrx.cut_eq hups.1 hups.2 hq
    rw [← ht.1]
    exact hxn q ⟨b, by rw [regions_tail]; exact List.mem_append_left _ hbm, hin⟩
  -- the three steps of the claimed block are `absorb`'s hashes, the climb and the arrival
  have e3 : runAbsorb cx.π 3 (.claimed (first / 2 ^ cx.sh.b * 2 ^ cx.sh.b) (cx.rows (first / 2 ^ cx.sh.b))) x.1 =
      runAbsorb keccakF1600 2 (.node 64 x.1.cut (first >>> x.1.cut)
        ((ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut))
        (Absorb.hashedSt x.1 first xs) := by
    rw [hfst, ← hrows, hcx.hπ]
    show runAbsorb keccakF1600 2
      (absorbStep keccakF1600 (.claimed first
        (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs)) x.1).2
      (absorbStep keccakF1600 (.claimed first
        (ProverAsm.Contract.Commit.Merkle.rowsOf x.1.leaves.rowBytes xs)) x.1).1 = _
    simp only [absorbStep_claimed]
  have hr3 : RepMem pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0 s4.data.dmem
      (runAbsorb cx.π 3 (.claimed (first / 2 ^ cx.sh.b * 2 ^ cx.sh.b) (cx.rows (first / 2 ^ cx.sh.b))) x.1).1 := by
    rw [e3]; exact q2
  exact samePRep_arrive hL hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hc hcw hRy hy h2 hRep hst hrx hMe hr3
    fun q hj hnb ↦ q3 q (fun hq ↦ Or.elim hj (hsJ q (hsr q hq)) fun hh ↦ hheap q hh hq) hnb

end

end

#guard_axioms keepRows_eq
#guard_axioms samePRep_held
#guard_axioms samePRep_heldRun
#guard_axioms rep_heldRun
#guard_axioms claimed_step
#guard_axioms samePRep_arrive
#guard_axioms pSegs_two_run
#guard_axioms apreW_of_repP
#guard_axioms swap_arrive_read

end ProverAsm.Commit.X64.Keep
