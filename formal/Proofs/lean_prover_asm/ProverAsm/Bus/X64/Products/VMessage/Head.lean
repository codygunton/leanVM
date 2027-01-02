module

public import ProverAsm.Bus.X64.Products.VMessage.Step

/-!
# `vertical::message`'s task: the loop's head and the block's exit to it

`head` (directive 58, `incq %r12`): the loop's registers but the shift, the frame, the label
regions, the loop's words, the accumulators (ghosts `300 + k`) and the message (`348 + k`) in the
local area. Its facts (`PH`): the rest of the task's `Q`, the base ghosts' relations (`BaseG`), the
accumulators (`AccInv` over `accFacts`).

`bexit`: the block's last walk, from a block cut to `head`, its edge checked with the new ghosts
from `300` (the accumulators', those of `head` the walk changes) and the message's kept
(`msgKept`), the accumulators increased by `formula`'s products.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)

@[expose] public section

/-- **The loop's head** (directive 58). -/
def head : Cut2 where
  i := 58
  rs := baseRs
  regs := [(.rsp, .ptr 6 0), (.rbp, .ptr 0 40), (.r12, .var 29), (.r13, .var 30), (.r15, .var 31),
    (.r9, .var 28)]
  words := pushW ++ labW ++ localW ++ accW ++ msgW
  labels := labs
  aliases := [(.ptr 6 (-8), 7, 0)]
  bounds := alignB
  ro := [2, 3, 4, 5]
  born := [6, 7]
  dirty := dirtyB

/-- The base ghosts' relations: the return slot below the local area, the local area 64-aligned,
the table 32-aligned. -/
def BaseG (g : Nat → BitVec 64) : Prop :=
  g 22 = g 21 - 8#64 ∧ (g 21).toNat % 64 = 0 ∧ (g 19).toNat % 32 = 0

/-- The head's facts: `Q`, `BaseG`, the accumulators' sums `S`. -/
def PH (Q : (Nat → BitVec 64) → MachineData → Prop) (S : Nat → E) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  Q g d ∧ BaseG g ∧ AccInv accFacts g S

/-- The message's ghosts kept by `σ`. -/
def msgKept (σ : List (Nat × Sym)) : Bool :=
  (List.range 12).all fun j => σ.lookup (348 + j) == some (.var (348 + j))

end

public section

theorem accHas_accFacts : accHas accFacts = true := by decide

theorem dirtyB_lt : ∀ q ∈ dirtyB, q.1 < 8 := by decide

section
variable [Host] {k : Nat}

/-- **The block's exit to the head**: a walk from the block cut `A` with one leaf at `head`, its
edge and facts checked. -/
theorem bexit {C : ProverAsm.Runtime.X64.WConf} (hp : Placed ProverX64V3Clmul.Bus.MessageClosure0.code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} [hW : BlkW C k0.toCut m0 48 Q]
    {G : ProverAsm.Model.Gkr.Vertical.Group} {e : Fin 8 → E} {A : Cut2} (hAr : A.rs = blockRs)
    (hAd : A.dirty = dirtyB)
    (hQ : ∀ g g' d d', (∀ j < 300, g' j = g j) → (∀ j < 12, g' (348 + j) = g (348 + j)) →
      SameOutside d.dmem d'.dmem (InLim (k0.envAt k g d) dirtyB) → d'.df = d.df → Q g d → Q' g' d')
    (hload : LoadsOk k Q G e) {F : List (Nat × Fact At)} {S : Nat → E}
    {formula : Nat → List (List At × List At)} {lf : Leaf}
    (hw : run ProverX64V3Clmul.Bus.MessageClosure0.code VMessage.jt [head.i] A.i A.S = some [lf])
    (hstop : lf.stop = .at head.i)
    (hok : edgeOk2 (σAt lf.S head 300) A head 8 lf.S dirtyB = true)
    (hf : factsOk Rz (σAt lf.S head 300) F accFacts (mulSumSpec Rz formula) = true)
    (hn : accNew (σAt lf.S head 300) accFacts = true) (hm : msgKept (σAt lf.S head 300) = true)
    (hAo : A.ro = k0.ro) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out (fun _ _ => False) A (PB Q G e F S) g st) :
    Eventually C.tr (fun st' => ∃ g', (∀ j < 300, g' j = g j) ∧
      At2 k m0 48 Out (fun _ _ => False) head
        (PH Q' fun j => S j + mulSumVal (arith 8 G e) formula j) g' st') st := by
  obtain ⟨hq, hg, hF, hI⟩ := hA.p
  refine At2.walkWr hp hA (wIn_congr (hAr.trans (show blockRs = k0.rs from rfl)) hAo (hW.wr g st.data hA.fixed hq)) hw ⟨by show Stop.RetOk _ _ lf.stop; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hmt, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  set σ := σAt lf.S head 300
  set env := A.envAt k g st.data
  have hlow : ∀ j < 300, gOf σ env j = g j := fun j hj =>
    gOf_none (lookup_none_of_keys (fun q hq => σAt_keys q hq) hj)
  have hmsg : ∀ j < 12, gOf σ env (348 + j) = g (348 + j) := by
    intro j hj
    have := List.all_eq_true.mp hm j (List.mem_range.mpr hj)
    rw [beq_iff_eq] at this
    rw [gOf_some this]
    rfl
  have hg' : BaseG (gOf σ env) := by
    obtain ⟨a, -, c, d, -⟩ := hg
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hlow _ (by decide : (22 : Nat) < 300),
      hlow _ (by decide : (21 : Nat) < 300), hlow _ (by decide : (19 : Nat) < 300)] <;> assumption
  have hww : writesWithin lf.S dirtyB = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim env dirtyB) :=
    hmt.sameOutside_within hA.wf hww
  have hbase : baseRs.map (fun p => (gOf σ env p.1, p.2)) = baseRs.map (fun p => (g p.1, p.2)) := by
    simp only [baseRs, List.map_cons, List.map_nil, hlow _ (by decide : (17 : Nat) < 300),
      hlow _ (by decide : (5 : Nat) < 300), hlow _ (by decide : (4 : Nat) < 300),
      hlow _ (by decide : (18 : Nat) < 300), hlow _ (by decide : (19 : Nat) < 300),
      hlow _ (by decide : (20 : Nat) < 300), hlow _ (by decide : (21 : Nat) < 300),
      hlow _ (by decide : (22 : Nat) < 300)]
  have hreg : ∀ r < 8, (head.envAt k (gOf σ env) st'.data).regions[r]? = env.regions[r]? := by
    intro r hr
    rw [show (head.envAt k (gOf σ env) st'.data).regions = baseRs.map fun p => (gOf σ env p.1, p.2)
      from rfl, blk_regions hAr, hbase, blockRs, List.map_append,
      List.getElem?_append_left (by simp only [List.length_map, baseRs, List.length_cons, List.length_nil]; omega)]
  have hl : ∀ r off q, (arith 8 G e).load r off = some q →
      env.load r off 8 = lwk q.2.1 ((arith 8 G e).val q.1 q.2.2) := fun r off q h => by
    rw [blk_load hAr]; exact hload g st.data hq r off q h
  refine .done _ ⟨_, hlow, hA.next hmt hpc hok (fresh2_none (by decide)) ?_ ?_ (fun a h => ?_)
    ⟨hQ g _ st.data st'.data hlow hmsg (blk_inLim hAr g st.data ▸ hso) hmt.df hq, hg',
      accInv_step (arith_ok 8 G e) (by rw [factsOk_arith, mulSumSpec_arith]; exact hf) hF hl hI
        (accNew_sound hn) (accHas_sound accHas_accFacts)⟩⟩
  · intro q hq
    simp only [head, List.mem_singleton] at hq
    subst hq
    show (head.envAt k (gOf σ env) st'.data).base 6 + BitVec.ofInt 64 (-8) =
      (head.envAt k (gOf σ env) st'.data).base 7 + BitVec.ofInt 64 0
    obtain ⟨h22, -⟩ := hg'
    have b6 : (head.envAt k (gOf σ env) st'.data).base 6 = gOf σ env 21 :=
      Env.base_eq (show (head.envAt k (gOf σ env) st'.data).regions[6]? = some (gOf σ env 21, 5696) from rfl)
    have b7 : (head.envAt k (gOf σ env) st'.data).base 7 = gOf σ env 22 :=
      Env.base_eq (show (head.envAt k (gOf σ env) st'.data).regions[7]? = some (gOf σ env 22, 8) from rfl)
    rw [b6, b7, h22, show BitVec.ofInt 64 (-8) = -8#64 by decide, BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · obtain ⟨-, h21, h19⟩ := hg'
    have hal : ∀ (r j sz n : Nat), baseRs[r]? = some (j, sz) → (gOf σ env j).toNat % 2 ^ n = 0 → n ≤ 6 →
        ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (head.envAt k (gOf σ env) st'.data)).toNat < 1 :=
      fun r j sz n hr hbn hn => by
        show (BinOp.apply .and .W64 ((head.envAt k (gOf σ env) st'.data).base r + BitVec.ofInt 64 0)
          (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
        rw [Env.base_eq (show (head.envAt k (gOf σ env) st'.data).regions[r]? = some (gOf σ env j, sz) by
          rw [show (head.envAt k (gOf σ env) st'.data).regions = baseRs.map fun p => (gOf σ env p.1, p.2)
            from rfl, List.getElem?_map, hr]; rfl)]
        simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
    intro q hq
    simp only [head, alignB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hal 6 21 5696 6 rfl h21 le_rfl
    · exact hal 6 21 5696 5 rfl (by omega) (by omega)
    · exact hal 4 19 32 5 rfl h19 (by omega)
  · rcases h with h | h
    · left
      rw [hAd] at h
      obtain ⟨q, hq', b, sz, hb, h1, h2⟩ := h
      have hq8 : q.1 < 8 := by rcases List.mem_append.mp hq' with hq' | hq' <;> exact dirtyB_lt q hq'
      exact ⟨q, by rcases List.mem_append.mp hq' with hq' | hq' <;> exact hq', b, sz,
        by rw [hreg q.1 hq8]; exact hb, h1, h2⟩
    · exact h.elim

end

end

end ProverAsm.Bus.X64.Products.VMessage
