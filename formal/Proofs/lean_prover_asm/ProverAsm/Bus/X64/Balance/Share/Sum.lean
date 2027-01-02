module

public import ProverAsm.Bus.X64.Balance.Share.Copy
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Model.Bus.Balance.ShareEquiv
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The sum of the bytecode's share in `leaf::prove_balance` (directives 5489 to 5552)

- `sumTo_dot`: the code's sum is the specification's inner product.
- `sum_step`: the sixteen products, to the value in the frame's `208` and RBX (`AtValue`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Bus.X64.Balance.Share
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim dot)
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverAsm.Bus.X64.Products.FoldWord (foldOk foldOk_eval lwk_add)

set_option Elab.async false

@[expose] public section

/-- Term `i` of the share. -/
def shareTerm (c : Call) (s : BusState) (i : Nat) : E := s.w.toArray.getD i 0 * (theSlots c s).getD i 0

/-- **The sum so far is `x`**: its first two words at the frame's `208`, the third in RBX. -/
structure AtValue [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (sb wb : BitVec 64) (x : E) (m : MachineData) : Prop where
  sum : AtSum c F z Fs Cs pv s sp bytes σ' lines sb wb m
  rbx : reg m .rbx = lwk 2 x
  w0 : FW c m 208 (lwk 0 x).toNat
  w1 : FW c m 216 (lwk 1 x).toNat

/-- The value that the walk wrote in the 8 bytes at `o` of the frame. -/
def memSym (S : SState) (o : Nat) : Sym := match S.mem.find? fun w ↦ w.r == 0 && w.off == o with
  | some w => w.v
  | none => .lit 0

/-- The word at `o` of the frame is ghost `lv` XOR limb `i` of the product of the ghosts from `30` and from `36`. -/
def wordOk (S : SState) (o lv i : Nat) : Bool := hasWord Share.atT S 0 o (memSym S o) && foldOk (memSym S o) lv i (gv 30) (gv 36)

/-- The ghosts of term `j` of the sum over the tables `ws` and `ss`. -/
def termG [Kraken.Labels] (ws ss : Array E) (sb wb : BitVec 64) (j : Nat) (x : E) : List (BitVec 64) :=
  [nibAddr, wb + BitVec.ofNat 64 (24 * j), sb + BitVec.ofNat 64 (24 * j), wb, sb, 0, BitVec.ofNat 64 (16 + 24 * j), 0, lwk 0 x, lwk 1 x, lwk 2 x, 0,
    lwk 0 (ws.getD j 0), lwk 1 (ws.getD j 0), lwk 2 (ws.getD j 0), 0, 0, 0, lwk 0 (ss.getD j 0), lwk 1 (ss.getD j 0), lwk 2 (ss.getD j 0)]

end

public section

/-- **The sum is the inner product.** -/
theorem sumTo_dot (a b : Array E) (n : Nat) (ha : a.size = n) (hb : b.size = n) : sumTo n (fun i ↦ a.getD i 0 * b.getD i 0) = dot a.toList b.toList := by
  have e : List.zipWith (· * ·) a.toList b.toList = (List.range n).map fun i ↦ a.getD i 0 * b.getD i 0 := by
    refine List.ext_getElem (by simp [ha, hb]) fun i h1 h2 ↦ ?_
    have h3 : i < n := by simpa using h2
    simp [Array.getD, ha, hb, h3]
  unfold sumTo dot
  rw [e, List.foldl_map]

attribute [local irreducible] theSlots

section
variable [Host] {k S0 Sw j : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge}
  {bytes : List UInt8} {sb wb : BitVec 64}

/-- The limbs of the term's two factors. -/
theorem termG_limbs {ws ss : Array E} {d : MachineData} {x : E} : (∀ m < 3, (gv 30 m).eval (Share.atT.envAt k (ghosts c.m0 2456 (termG ws ss sb wb j x)) d) = lwk m (ws.getD j 0)) ∧
    ∀ m < 3, (gv 36 m).eval (Share.atT.envAt k (ghosts c.m0 2456 (termG ws ss sb wb j x)) d) = lwk m (ss.getD j 0) := by
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩ <;> interval_cases m <;> rfl

/-- The value's words in the frame after a term. -/
theorem wordOk_eval {ws ss : Array E} {st' : MachineState} {lf : Leaf} {x : E} {o i : Nat} (hl : lf.Holds (Share.atT.envAt k (ghosts c.m0 2456 (termG ws ss sb wb j x)) st.data) k st') (hi : i < 3) (h : wordOk lf.S (o + 8) (26 + i) i = true) :
    FW c st'.data o (lwk i (x + ws.getD j 0 * ss.getD j 0)).toNat := by
  unfold wordOk at h
  rw [Bool.and_eq_true] at h
  refine fwout (rs := [(nibAddr, 16), (wb + BitVec.ofNat 64 (24 * j), 24), (sb + BitVec.ofNat 64 (24 * j), 24)]) rfl hl h.1 (congrArg BitVec.toNat ?_)
  have ha : (Share.atT.envAt k (ghosts c.m0 2456 (termG ws ss sb wb j x)) st.data).vars (26 + i) = lwk i x := by interval_cases i <;> rfl
  rw [foldOk_eval h.2, ProverAsm.Bus.X64.ProductsInto.Kernel.net_red hi termG_limbs.1 termG_limbs.2, ha, lwk_add hi]

/-- The third word, in RBX, after a term. -/
theorem rbx_eval {ws ss : Array E} {st' : MachineState} {lf : Leaf} {x : E} (hl : lf.Holds (Share.atT.envAt k (ghosts c.m0 2456 (termG ws ss sb wb j x)) st.data) k st') (h : limbOk lf.S .rbx 28 2 (gv 30) (gv 36) = true) :
    reg st'.data .rbx = lwk 2 (x + ws.getD j 0 * ss.getD j 0) := limbOk_eval hl (a := x) h (by decide) termG_limbs.1 termG_limbs.2 rfl

/-- The three regions of a term beside the frame: the nibble table, the weight, the slot. -/
@[expose] def termR [Kraken.Labels] (sb wb : BitVec 64) (j : Nat) : List (BitVec 64 × Nat) := [(nibAddr, 16), (wb + BitVec.ofNat 64 (24 * j), 24), (sb + BitVec.ofNat 64 (24 * j), 24)]

theorem AtSum.regions (hE : AtEntry c) (h : AtSum c F z Fs Cs pv s sp bytes σ' lines sb wb st.data) (hj : j < 16) : AllOf (Seen c.S c.m0 64 st.data.dmem) (termR sb wb j) ∧ (termR sb wb j).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hb := h.pre.ctx.body
  have hX : ∀ b ∈ [(wb, 384), (sb, 384)], b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(wb, 384), (sb, 384)]) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have hne : (wb, 384) ≠ (sb, 384) := by
    have hn := own_nodup hb.call
    rw [List.nodup_append, List.nodup_append] at hn
    have := hn.2.1.2.1
    simp only [List.nodup_cons, List.mem_singleton] at this
    exact this.1
  exact table_regions hE hb (hX _ List.mem_cons_self) (hX _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) hne (o := 24 * j) (o' := 24 * j) (w := 24) (by decide) (by show _ ≤ 384; omega) (by show _ ≤ 384; omega)

/-- **The state after a term**, at a leaf of its walk. -/
theorem AtValue.turn {st' : MachineState} {lf : Leaf} {x : E} (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb x st.data) (hj : j < 16) (hl : lf.Holds (Share.atT.envAt k (ghosts c.m0 2456 (termG s.w.toArray (theSlots c s) sb wb j x)) st.data) k st')
    (e1 : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (e2 : writesWithin lf.S [(0, 216, 232)] = true) (e3 : lf.S.reg .r13 = some (.var 21)) (e4 : (limbOk lf.S .rbx 28 2 (gv 30) (gv 36) && wordOk lf.S 216 26 0 && wordOk lf.S 224 27 1) = true) :
    AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb (x + shareTerm c s j) st'.data := by
  simp only [Bool.and_eq_true] at e4
  obtain ⟨hr, hpw⟩ := h.sum.regions hE hj
  obtain ⟨g1, g2⟩ := h.sum.pre.walk (wb := []) (bs := [(wb, 384), (sb, 384)]) (rs := termR sb wb j) hE hS rfl hr hpw hl e1 e2 (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
  refine ⟨⟨g1, tmpl_reg (st := st) hl e3, g2.fw h.sum.buf (by decide) (by omega), (Eqs.ofOwn g2.own (.inr ⟨_, List.mem_cons_self, rfl, by rw [h.sum.pre.wLen]⟩)).es h.sum.weights,
    (Eqs.ofOwn g2.own (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by rw [slots_len]⟩)).es h.sum.slots⟩, ?_, wordOk_eval (o := 208) (i := 0) hl (by decide) e4.1.2, wordOk_eval (o := 216) (i := 1) hl (by decide) e4.2⟩
  exact rbx_eval hl e4.1.1

/-- **A term of the sum** (directives 5493 to 5552). -/
theorem term_step {x : E} {R : MachineState → Prop} (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb x st.data) (hj : j < 16) (hpc : st.pc = Host.addrOf (k + 5493)) (hrax : reg st.data .rax = BitVec.ofNat 64 (16 + 24 * j))
    (next : j < 15 → ∀ st', st'.pc = Host.addrOf (k + 5493) → AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb (x + shareTerm c s j) st'.data → reg st'.data .rax = BitVec.ofNat 64 (16 + 24 * (j + 1)) → Eventually (step1 Host.exe) R st')
    (last : j = 15 → ∀ st', st'.pc = Host.addrOf (k + 5552) → AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb (x + shareTerm c s j) st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hb := h.sum.pre.ctx.body
  obtain ⟨hr, hpw⟩ := h.sum.regions hE hj
  obtain ⟨-, t2, t3, t4, -⟩ := hE.nibbles hb
  have al : ∀ b : BitVec 64, BinOp.apply .add .W64 b (BitVec.ofNat 64 (16 + 24 * j)) = b + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 16 := fun b ↦ by
    rw [add64, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 16]
  have wl : s.w.toArray.size = 16 := by rw [List.size_toArray, h.sum.pre.wLen]
  have sl : (theSlots c s).size = 16 := slots_len c s
  have wd : ∀ l < 3, WordAt st.data.dmem (wb + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * l)) 8 (lwk l (s.w.toArray.getD j 0)).toNat := fun l hl ↦ by
    have := es_word (xs := s.w.toArray) (by rw [List.toList_toArray]; exact h.sum.weights) (i := j) (by omega) hl
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have sd : ∀ l < 3, WordAt st.data.dmem (sb + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * l)) 8 (lwk l ((theSlots c s).getD j 0)).toNat := fun l hl ↦ by
    have := es_word h.sum.slots (i := j) (by omega) hl
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h400 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (16 + 24 * j)) = BitVec.ofNat 64 (16 + 24 * (j + 1)) := step_add 16 24 j
  have hend : ∀ b, (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (16 + 24 * j))) (BitVec.ofNat 64 400)) = b → (b = false ↔ j = 15) := fun b hb ↦ by
    rw [h400] at hb
    rw [← hb]
    clear * - hj
    interval_cases j <;> decide
  refine hb.go (A := Share.atT) (vs := termG s.w.toArray (theSlots c s) sb wb j x) (rs := termR sb wb j) hE hS hp Share.wT rfl hr hpw hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.sum.r13, hrax, h.rbx, trivial⟩
    ⟨⟨rfl, ?_⟩, ⟨rfl, t3⟩, ⟨rfl, wd 0 (by decide)⟩, ⟨rfl, wd 1 (by decide)⟩, ⟨rfl, wd 2 (by decide)⟩, ⟨rfl, sd 0 (by decide)⟩, ⟨rfl, sd 1 (by decide)⟩, ⟨rfl, sd 2 (by decide)⟩, ⟨rfl, fwin h.sum.buf rfl⟩, ⟨rfl, fwin h.w0 rfl⟩, ⟨rfl, fwin h.w1 rfl⟩, trivial⟩
    ⟨al wb, al sb, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, hE.slotAt hS (o := 208) (by decide) (by decide), trivial⟩ trivial ⟨trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · show WordAt _ (nibAddr + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact t2
  · show (BinOp.apply .and .W64 (nibAddr + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact aligned t4
  · have hj' : j ≠ 15 := fun e ↦ absurd ((hend _ hl.2.1.1).mpr e) (by decide)
    exact next (by omega) st' hl.2.2 (h.turn hE hS hj hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) ((tmpl_reg (st := st) hl (v := .bin .add .W64 (.lit 24) (.var 24)) (by decide +kernel)).trans h400)
  · exact last ((hend _ hl.2.1.1).mp rfl) st' hl.2.2 (h.turn hE hS hj hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **The terms from `j` on.** -/
theorem sum_loop (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) : ∀ (t j : Nat) {st : MachineState}, j + t = 15 → AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb (sumTo j (shareTerm c s)) st.data → st.pc = Host.addrOf (k + 5493) →
    reg st.data .rax = BitVec.ofNat 64 (16 + 24 * j) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5552) ∧ AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb (sumTo 16 (shareTerm c s)) st'.data) st := by
  intro t
  induction t with
  | zero => ?_
  | succ t ih => ?_
  all_goals
    intro j st ht h hpc hrax
    refine term_step hE hS hp h (by omega) hpc hrax (fun hlt st' pc' h' hr' ↦ ?_) fun e st' pc' h' ↦ ?_
  · omega
  · subst e
    rw [← sumTo_succ] at h'
    exact .done _ ⟨pc', h'⟩
  · rw [← sumTo_succ] at h'
    exact ih (j + 1) (by omega) h' pc' hr'
  · omega

/-- **The share's value** (directives 5489 to 5552). -/
theorem sum_step (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : AtSum c F z Fs Cs pv s sp bytes σ' lines sb wb st.data) (hpc : st.pc = Host.addrOf (k + 5489)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5552) ∧ AtValue c F z Fs Cs pv s sp bytes σ' lines sb wb (dot s.w (theSlots c s).toList) st'.data) st := by
  have hb := h.pre.ctx.body
  let vs : List (BitVec 64) := [0, wb]
  have hrs : Share.atT0.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  have zero : ∀ m < 3, lwk m (0 : E) = BitVec.ofNat 64 0 := by decide +kernel
  have e : sumTo 16 (shareTerm c s) = dot s.w (theSlots c s).toList := by
    have := sumTo_dot s.w.toArray (theSlots c s) 16 (by rw [List.size_toArray, h.pre.wLen]) (slots_len c s)
    rwa [List.toList_toArray] at this
  refine hb.go (A := Share.atT0) (vs := vs) hE hS hp Share.wT0 hrs trivial .nil hpc ⟨hb.call.rsp.trans (body_rsp 2456), h.r13, trivial⟩ trivial trivial trivial ⟨hE.slotAt hS (o := 208) (by decide) (by decide), trivial⟩ trivial ⟨trivial, trivial⟩ ⟨fun st1 hl _ ↦ ?_, trivial⟩
  obtain ⟨g1, g2⟩ := h.pre.walk (wb := []) (bs := [(wb, 384), (sb, 384)]) (lim := [(0, 216, 232)]) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide)) (fun b hb ↦ by cases hb)
    (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
  refine e ▸ sum_loop hE hS hp 15 0 rfl ⟨⟨g1, tmpl_reg (st := st) hl (v := .var 19) (by decide +kernel), g2.fw h.buf (by decide) (by omega), (Eqs.ofOwn g2.own (.inr ⟨_, List.mem_cons_self, rfl, by rw [h.pre.wLen]⟩)).es h.weights,
    (Eqs.ofOwn g2.own (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by rw [slots_len]⟩)).es h.slots⟩, ?_, ?_, ?_⟩ hl.2.2 (tmpl_reg (st := st) hl (v := .lit 16) (by decide +kernel))
  · rw [sumTo_zero, zero 2 (by decide)]
    exact tmpl_reg (st := st) hl (v := .lit 0) (by decide +kernel)
  · rw [sumTo_zero, zero 0 (by decide)]
    exact fwout hrs hl (x := .lit 0) (by decide +kernel) rfl
  · rw [sumTo_zero, zero 1 (by decide)]
    exact fwout hrs hl (x := .lit 0) (by decide +kernel) rfl

#guard_axioms sum_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
