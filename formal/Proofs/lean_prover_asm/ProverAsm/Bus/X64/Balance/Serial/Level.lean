module

public import ProverAsm.Bus.X64.Balance.Serial.Stage
import ProverAsm.Bus.X64.Balance.Serial.Loop
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
import ProverAsm.Model.Bus.Leaves.FillEq
import ProverAsm.Bus.X64.LayoutTables.AddScaled.Scan
import ProverAsm.Heavy

/-!
# The serial pass: a level after its products

- `side_lists`: the levels of the model as lists of scalars: the side's last leaves `xs`, the products of four `prods xs`, the products of sixteen.
- `stage_end`: from the return of `products_into` to the end of the level, over the three ways of the code.
- `Pass.write`: the state of the pass after a write of slots of one level.
- Numbers as the code computes them: `mask_eval`, `setbe_eval` and their like.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (Levels LeafBlock writeAt size_writeAt getElem?_writeAt paddedProducts size_paddedProducts getElem?_writeAt_hi)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (SlotsAt)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-- **Only the bytes `lo` to `lo + n` of the block `W` and the stack below the frame differ** among what the body holds. -/
def Wrote (c : Call) (own : List (BitVec 64 × Nat)) (W : BitVec 64 × Nat) (lo n : Nat) (m m' : MachineData) : Prop :=
  ∀ x, x = psRegion c ∨ x ∈ own → ∀ q, InRange x.1 x.2 q → ¬ InRange (off W.1 lo) n q → m'.dmem.get? q = m.dmem.get? q

end

public section

/-! ## Numbers -/

theorem nat_mask {x : Nat} (h : x < 2 ^ 59) : x &&& 576460752303423484 = x / 4 * 4 := by
  rw [show (576460752303423484 : Nat) = (2 ^ 57 - 1) <<< 2 by decide, show x / 4 * 4 = (x >>> 2) <<< 2 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h2 : 2 ≤ i
  · rw [show 2 + (i - 2) = i by omega]
    by_cases h3 : i < 59
    · simp [h2, show i - 2 < 57 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h2]

theorem mask_eval {x : BitVec 64} (h : x.toNat < 2 ^ 59) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 576460752303423484)).toNat = x.toNat / 4 * 4 := by
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.toNat_and]
  exact nat_mask h

theorem mask_eval' {x : BitVec 64} (h : x.toNat < 2 ^ 59) : (BinOp.apply .and .W64 (BitVec.ofNat 64 576460752303423484) x).toNat = x.toNat / 4 * 4 := by
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.toNat_and]
  rw [Nat.and_comm]
  exact nat_mask h

theorem low3_eval (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 3)).toNat = x.toNat % 4 := by
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

theorem shr_eval (x : BitVec 64) {n : Nat} (hn : n < 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shr64 _ hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem sub_eval {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  simp only [BinOp.apply, ext_W64, low_W64]
  exact NativeRustcX64.Sym.toNat_sub_of_le _ _ h

theorem inc_eval {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) : (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  simp only [BinOp.apply, ext_W64, low_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- `24` times a number behind an address. -/
theorem at_eval (a x : BitVec 64) : BinOp.apply .add .W64 a (BinOp.apply .shl .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = off a (24 * x.toNat) := by
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide)]
  simp only [BinOp.apply, ext_W64, low_W64, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  rw [e]
  omega

/-- The byte of a condition is not `0`. -/
theorem flag_eval (x : BitVec 64) : CmpOp.eq.apply .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = false := by
  have e : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) = (1 : BitVec 8) := by
    have e1 : low .W8 (x.replaceLow (low .W8 (BitVec.ofNat 64 1))) = low .W8 (BitVec.ofNat 64 1) := ProverAsm.Bus.X64.LayoutTables.AddScaled.low_replaceLow .W8 x _
    exact e1.trans (by decide)
  have e2 : BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) = BitVec.ofNat 64 1 := by
    show ext .W8 (low .W8 _ &&& low .W8 _) = _
    rw [e]
    decide
  rw [e2]
  decide

/-- The assertion on the number of slots holds: the products are not more, and at most one less. -/
theorem slots_ok {f c : BitVec 64} (h1 : f.toNat ≤ c.toNat) (h2 : ((!CmpOp.ult.apply .W64 f c) && (!CmpOp.eq.apply .W64 f c)) = true) : False := by
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h2
  have a : f.toNat ≠ c.toNat := fun e ↦ by
    have := h2.2
    rw [BitVec.eq_of_toNat_eq e] at this
    simp [CmpOp.apply] at this
  have b : ¬ f.toNat < c.toNat := by simpa [CmpOp.apply, BitVec.ult] using h2.1
  omega

theorem slots_ok' {c p x : BitVec 64} (h1 : c.toNat ≤ p.toNat)
    (h2 : CmpOp.eq.apply .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (if (CmpOp.ult.apply .W64 c p || CmpOp.eq.apply .W64 c p) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 x (if (CmpOp.ult.apply .W64 c p || CmpOp.eq.apply .W64 c p) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true) : False := by
  have hc : (CmpOp.ult.apply .W64 c p || CmpOp.eq.apply .W64 c p) = true := by
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · have : CmpOp.ult.apply .W64 c p = true := by simpa [CmpOp.apply, BitVec.ult] using h
      rw [this]; rfl
    · rw [BitVec.eq_of_toNat_eq h]
      simp [CmpOp.apply]
  rw [ite_eq_left hc, flag_eval] at h2
  exact absurd h2 Bool.false_ne_true

/-! ## The levels as lists -/

theorem padded_list {cur : List E} {dst : Array (Option E)} (h : dst.size ≤ cur.length / 4 + 1) : paddedProducts (cur.map some).toArray dst = ((prods cur dst.size).map some).toArray := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < dst.size
  · rw [padded_get h hi]
    simp [prods, hi]
  · rw [Array.getElem?_eq_none (by rw [size_paddedProducts]; omega), Array.getElem?_eq_none (by simp [prods]; omega)]

/-- **The levels of a side after the pass**, as scalars: `xs` are the leaves from `tailM` on. -/
theorem side_lists (a : BalanceArgs) (s : BusState) (l : Nat) : ∃ xs : List E, xs.length = lenOf a s l - tailM a s l ∧ (∀ i, (hi : i < xs.length) → (valsM a s l)[tailM a s l + i]? = some (some xs[i])) ∧
    foursM a s l = writeAt ((levels1 a s).fours l) (tailM a s l / 4) ((prods xs ((lenOf a s l + 3) / 4 - tailM a s l / 4)).map some).toArray ∧
    sixteensM a s l = writeAt ((levels1 a s).sixteens l) (tailM a s l / 16) ((prods (prods xs ((lenOf a s l + 3) / 4 - tailM a s l / 4)) ((lenOf a s l + 15) / 16 - tailM a s l / 16)).map some).toArray := by
  obtain ⟨v, -, hv, -⟩ := tree_full a s l
  obtain ⟨ht, hc⟩ := tail_cases a s l
  have hz := valsM_size a s l
  have hz4 := fours1_size a s l
  have hz16 := sixteens1_size a s l
  obtain ⟨t, et⟩ : ∃ t, t = tailM a s l := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ N, N = lenOf a s l := ⟨_, rfl⟩
  simp only [← et, ← eN] at ht hc hv hz hz4 hz16 ⊢
  have hl : ((List.range (N - t)).map fun i ↦ v (t + i)).length = N - t := by simp
  have e1 : (valsM a s l).extract t (valsM a s l).size = (((List.range (N - t)).map fun i ↦ v (t + i)).map some).toArray := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < N - t
    · rw [Array.getElem?_extract, ite_eq_left (by rw [hz]; omega), hv _ (by omega)]
      simp [hi]
    · rw [Array.getElem?_eq_none (by rw [Array.size_extract, hz]; omega), Array.getElem?_eq_none (by simp; omega)]
  have e4 : (((levels1 a s).fours l).extract (t / 4) ((levels1 a s).fours l).size).size = (N + 3) / 4 - t / 4 := by rw [Array.size_extract, hz4]; omega
  have e16 : (((levels1 a s).sixteens l).extract (t / 16) ((levels1 a s).sixteens l).size).size = (N + 15) / 16 - t / 16 := by rw [Array.size_extract, hz16]; omega
  have hP : foursP a s l = ((prods ((List.range (N - t)).map fun i ↦ v (t + i)) ((N + 3) / 4 - t / 4)).map some).toArray := by
    unfold foursP
    rw [← et, e1, padded_list (by rw [e4, hl]; omega), e4]
  refine ⟨(List.range (N - t)).map fun i ↦ v (t + i), hl, fun i hi ↦ ?_, ?_, ?_⟩
  · rw [hl] at hi
    rw [hv _ (by omega)]
    simp
  · unfold foursM
    rw [← et, hP]
  · unfold sixteensM
    rw [← et, hP, padded_list (by rw [e16, prods_len]; omega), e16]

/-! ## The ways after the call -/

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st : MachineState} {k iz i1 i2 i3 iw o o' cn : Nat} {n b : Reg64} {W W' : BitVec 64 × Nat} {cur : List E}

omit [Host] in
theorem Wrote.sub {lo n lo' n' : Nat} {m m' : MachineData} (h : Wrote c own W lo' n' m m') (h1 : lo ≤ lo') (h2 : lo' + n' ≤ lo + n) (hw : W.1.toNat + (lo + n) < 2 ^ 64) : Wrote c own W lo n m m' := fun x hx q hq hn ↦ h x hx q hq fun hq' ↦ hn (by
  have e1 : (off W.1 lo').toNat = W.1.toNat + lo' := toNat_add_ofNat _ _ (by omega)
  have e2 : (off W.1 lo).toNat = W.1.toNat + lo := toNat_add_ofNat _ _ (by omega)
  have := (inRange_iff (by show _ + _ ≤ _; omega)).mp hq'
  exact (inRange_iff (by show _ + _ ≤ _; omega)).mpr (by omega))

omit [Host] in
theorem Wrote.trans {lo n : Nat} {m m1 m2 : MachineData} (h : Wrote c own W lo n m m1) (h' : Wrote c own W lo n m1 m2) : Wrote c own W lo n m m2 := fun x hx q hq hn ↦ (h' x hx q hq hn).trans (h x hx q hq hn)

omit [Host] in
theorem wrote_of {lo n : Nat} {L : List (Nat × Nat)} {m m' : MachineData} (h : Stay c L (psRegion c :: own) m m') : Wrote c own W lo n m m' := fun x hx q hq _ ↦ h.own x (List.mem_cons.mpr hx) q hq

/-- **From the return of `products_into` to the end of the level**, whose `cn` slots from `o'` on then have the products. `hway`: the code's walk to one of the three ways. -/
theorem stage_end {oc e v : Nat} (C : Chain iz i1 i2 i3 iw n b) (C' : WrOk iw oc e b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h1 : FW c st.data 160 1 ∧ FW c st.data 168 0) (ho : FW c st.data oc v) (hoc : oc + 8 ≤ 2528)
    (hW : W ∈ own) (hW' : W' ∈ own) (hb : reg st.data b = off W'.1 o') (hd : o' + 24 * cn ≤ W'.2) (hc : cur.length / 4 ≤ cn ∧ cn ≤ cur.length / 4 + 1) (hs : o + 24 * cur.length ≤ W.2) (bd : Body c σ' lines own 0 st.data)
    (hcur : ∀ i, (hi : i < cur.length) → BytesAt st.data.dmem (off (off W.1 o) (24 * i)) cur[i].toBytes) (hdone : ScalarsAt st.data.dmem (off W'.1 o') (cur.length / 4) (padAt cur))
    (hway : Eventually (step1 Host.exe) (fun st1 ↦ Body c σ' lines own 0 st1.data ∧ Stay c [] (psRegion c :: own) st.data st1.data ∧ reg st1.data .rbp = reg st.data .rbp ∧ reg st1.data b = reg st.data b ∧ Reaches st st1 ∧
      ((st1.pc = Host.addrOf (k + e) ∧ cur.length / 4 = cn ∧ (reg st1.data .rcx).toNat = v) ∨ (cur.length / 4 < cn ∧ (reg st1.data .r13).toNat = cur.length / 4 ∧ ((st1.pc = Host.addrOf (k + iz) ∧ cur.length % 4 = 0) ∨
        (st1.pc = Host.addrOf (k + i1) ∧ cur.length % 4 ≠ 0 ∧ reg st1.data .rax = off (off W.1 o) (24 * (cur.length / 4 * 4)) ∧ (reg st1.data n).toNat = cur.length % 4))))) st) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + e) ∧ Body c σ' lines own 0 st1.data ∧ FrSame c.m0 2456 (2456 + 8 + 64) [] st.data.dmem st1.data.dmem ∧ Wrote c own W' o' (24 * cn) st.data st1.data ∧
      ScalarsAt st1.data.dmem (off W'.1 o') cn (padAt cur) ∧ (reg st1.data .rcx).toNat = v ∧ reg st1.data .rbp = reg st.data .rbp ∧ reg st1.data b = reg st.data b ∧ Reaches st st1) st := by
  have hlt := (own_live bd.call hW').2.2.2.2.2
  refine hway.bind fun st1 ⟨b1, s1, e1, e2, r1, h⟩ ↦ ?_
  have hkeep : ∀ i < cur.length / 4, BytesAt st1.data.dmem (off (off W'.1 o') (24 * i)) (padAt cur i).toBytes := fun i hi ↦ by
    have h3 := (s1.held (.inr ⟨W', List.mem_cons_of_mem _ hW', rfl, Nat.le_refl _⟩)).sub (o := o' + 24 * i) (k := 24) (by omega)
    have := hdone i hi
    rw [off_off] at this ⊢
    exact h3.bytes (Nat.le_of_eq (eBytes_length _)) this
  rcases h with ⟨hpc, hn, hv⟩ | ⟨hlt4, h13, hst⟩
  · exact .done _ ⟨hpc, b1, s1.fr, wrote_of s1, hn ▸ hkeep, hv, e1, e2, r1⟩
  have hcn : cn = cur.length / 4 + 1 := by omega
  refine (tail_step (o := o) (o' := o') C C' hp hE hS b1 h13 ⟨s1.fw h1.1 rfl (by omega), s1.fw h1.2 rfl (by omega)⟩ (s1.fw ho rfl hoc) hoc hW hW' (e2.trans hb) (by omega) hs (fun i hi ↦ ?_) hst).mono fun st2 ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ ↦ ?_
  · have h3 := (s1.held (.inr ⟨W, List.mem_cons_of_mem _ hW, rfl, Nat.le_refl _⟩)).sub (o := o + 24 * i) (k := 24) (by omega)
    have := hcur i hi
    rw [off_off] at this ⊢
    exact h3.bytes (Nat.le_of_eq (eBytes_length _)) this
  have hW2 : Wrote c own W' (o' + 24 * (cur.length / 4)) 24 st1.data st2.data := p4
  refine ⟨p1, p2, (s1.fr.trans p3).mono rfl, (wrote_of s1).trans (hW2.sub (by omega) (by omega) (by omega)), fun i hi ↦ ?_, p6, p7.trans e1, p8.trans e2, r1.trans p9⟩
  by_cases hi' : i < cur.length / 4
  · have := hkeep i hi'
    intro j hj
    rw [eBytes_length] at hj
    have h5 := this j (by rw [eBytes_length]; exact hj)
    rw [off_off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h5 ⊢
    rw [← h5]
    have e3 : (W'.1 + BitVec.ofNat 64 (o' + 24 * i + j)).toNat = W'.1.toNat + (o' + 24 * i + j) := toNat_add_ofNat _ _ (by omega)
    refine hW2 W' (.inr hW') _ (inRange_lt' (by omega)) fun hx ↦ ?_
    have e4 : (off W'.1 (o' + 24 * (cur.length / 4))).toNat = W'.1.toNat + (o' + 24 * (cur.length / 4)) := toNat_add_ofNat _ _ (by omega)
    have := (inRange_iff (by show _ + _ ≤ _; omega)).mp hx
    omega
  · obtain rfl : i = cur.length / 4 := by omega
    rw [off_off]
    exact p5

end

/-! ## The state after a level's write -/

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {v : Levels} {m m' : MachineData} {k l t : Nat} {ys : List E}

/-- **Across a step that writes the scalars `ys` from slot `t` of level `k` of side `l` on**, and the pass's words of the frame. -/
theorem Pass.write (hE : AtEntry c) (h : Pass c F B V G ts s sp σ' lines v m) (hb' : Body c σ'' lines (ownS c F B V G ts s) 0 m') (hk : k < 3) (hl : l < 3) (ht : t + ys.length ≤ (levelAt v k l).size)
    (hf : FrSame c.m0 2456 (2456 + 8 + 64) passL m.dmem m'.dmem) (hw : Wrote c (ownS c F B V G ts s) (levB c V s k l) (24 * t) (24 * ys.length) m m')
    (hy : ∀ i, (hi : i < ys.length) → BytesAt m'.dmem (off (off (V k l) (24 * t)) (24 * i)) ys[i].toBytes) : Pass c F B V G ts s sp σ'' lines (put v k l (writeAt (levelAt v k l) t (ys.map some).toArray)) m' := by
  have hWo : levB c V s k l ∈ ownS c F B V G ts s := levB_own hk hl
  have hz := h.size k hk l hl
  have hcap := size_cap (c := c) (s := s) (k := k) (l := l)
  have hlt : (V k l).toNat + 24 * levCap (levels1 c.a s) k l < 2 ^ 64 := (own_live h.base.body.call hWo).2.2.2.2.2
  have hys : (ys.map some).toArray.size = ys.length := by simp
  have e1 : (off (V k l) (24 * t)).toNat = (V k l).toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
  refine h.set hE hb' hk hl (size_writeAt _ _ _) ⟨hf, fun y hy q hq ↦ ?_⟩ ?_
  · have hy' : y = psRegion c ∨ y ∈ ownS c F B V G ts s ∧ y ≠ levB c V s k l := (List.mem_cons.mp hy).imp_right fun h ↦ ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
    refine hw y (hy'.imp_right (·.1)) q hq fun hx' ↦ ?_
    have hin' : InRange (levB c V s k l).1 (levB c V s k l).2 q := by
      have := (inRange_iff (show (off (V k l) (24 * t)).toNat + 24 * ys.length ≤ 2 ^ 64 by omega)).mp hx'
      exact (inRange_iff (show (V k l).toNat + 24 * levCap (levels1 c.a s) k l ≤ 2 ^ 64 by omega)).mpr (by omega)
    rcases hy' with rfl | ⟨hy1, hy2⟩
    · exact h.base.body.call.own_ps hE.home hWo hin' hq
    · exact hy2 (own_eq h.base.body.call hy1 hWo hq hin')
  · have hm : Mapped m'.dmem (levB c V s k l).1 (levB c V s k l).2 := (own_live hb'.call hWo).1
    refine slots_write (h.levels k hk l hl).2 (slots_of_scalars (by show _ + _ ≤ _; omega) (fun i hi ↦ ?_) hy) fun i hi hc ↦ ?_
    · have := hm (24 * t + i) (show _ < 24 * levCap (levels1 c.a s) k l by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · rw [hys] at hc
      have e2 : (V k l + BitVec.ofNat 64 i).toNat = (V k l).toNat + i := toNat_add_ofNat _ _ (by omega)
      refine hw _ (.inr hWo) _ (inRange_lt' (show i < 24 * levCap (levels1 c.a s) k l by omega)) fun hx ↦ ?_
      have := (inRange_iff (show (off (V k l) (24 * t)).toNat + 24 * ys.length ≤ 2 ^ 64 by omega)).mp hx
      omega

end

#guard_axioms stage_end
#guard_axioms Pass.write

end

end ProverAsm.Bus.X64.Balance.Serial
