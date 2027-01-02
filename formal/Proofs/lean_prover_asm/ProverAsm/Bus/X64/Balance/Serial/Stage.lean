module

public import ProverAsm.Bus.X64.Balance.Serial.Pass
public import ProverAsm.Bus.X64.Balance.Serial.Last
import ProverAsm.Bus.X64.Balance.Serial.Loop
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Heavy

/-!
# The serial pass: one level's products (x86-64)

`into_step`: a call of `products_into` from a level's last elements to the next level. `tail_step`: the product of what is left, written behind them. Both give the slots of the next level as the scalars `padAt cur i`.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (Levels writeAt size_writeAt getElem?_writeAt)
open ProverAsm.Contract.Bus.Callees (SlotsAt)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

/-- The scalars from `p` on are `f`'s. -/
def ScalarsAt (d : DataMem) (p : BitVec 64) (n : Nat) (f : Nat → E) : Prop := ∀ i < n, BytesAt d (off p (24 * i)) (f i).toBytes

/-- The products of fours of `cur`, `n` of them. -/
def prods (cur : List E) (n : Nat) : List E := (List.range n).map (padAt cur)

end

public section

theorem prods_len (cur : List E) (n : Nat) : (prods cur n).length = n := by simp [prods]

theorem prods_get {cur : List E} {n i : Nat} (hi : i < (prods cur n).length) : (prods cur n)[i] = padAt cur i := by simp [prods]

theorem scalars_of_es {d : DataMem} {p : BitVec 64} {xs : List E} {f : Nat → E} (h : EsAt d p xs) (hf : ∀ i, (hi : i < xs.length) → xs[i] = f i) : ScalarsAt d p xs.length f := fun i hi j hj ↦ by
  have hj' : j < 24 := by rwa [eBytes_length] at hj
  have e := ProverAsm.Bus.X64.ProductsInto.flatMap_getElem?_uniform E.toBytes ProverAsm.Bus.X64.ProductsInto.E.toBytes_length xs (j := i) hj'
  rw [List.getElem?_eq_getElem hi, Option.bind_some] at e
  obtain ⟨hl, e2⟩ := List.getElem?_eq_some_iff.mp (e.trans (List.getElem?_eq_getElem (by rw [eBytes_length]; exact hj')))
  have := h.2 _ hl
  rw [e2] at this
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this]
  congr 2
  rw [hf i hi]

theorem es_of_scalars {d : DataMem} {p : BitVec 64} {xs : List E} (hw : NoWrap p (24 * xs.length)) (h : ∀ i, (hi : i < xs.length) → BytesAt d (off p (24 * i)) xs[i].toBytes) : EsAt d p xs := by
  refine ⟨hw, fun q hq ↦ ?_⟩
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform E.toBytes ProverAsm.Bus.X64.ProductsInto.E.toBytes_length xs
  rw [hl] at hq
  have h1 : q / 24 < xs.length := by omega
  have h2 : q % 24 < 24 := by omega
  have e := ProverAsm.Bus.X64.ProductsInto.flatMap_getElem?_uniform E.toBytes ProverAsm.Bus.X64.ProductsInto.E.toBytes_length xs (j := q / 24) h2
  rw [Nat.div_add_mod, List.getElem?_eq_getElem h1, Option.bind_some] at e
  have h3 := h (q / 24) h1 (q % 24) (by rw [eBytes_length]; exact h2)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h3
  rw [h3, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, e]

/-- Scalars as a level's slots. -/
theorem slots_of_scalars {d : DataMem} {p : BitVec 64} {xs : List E} (hw : NoWrap p (24 * xs.length)) (hm : Mapped d p (24 * xs.length)) (h : ∀ i, (hi : i < xs.length) → BytesAt d (off p (24 * i)) xs[i].toBytes) : SlotsAt d p (xs.map some).toArray := by
  have hs : (xs.map some).toArray.size = xs.length := by simp
  refine ⟨by rw [hs]; exact hw, by rw [hs]; exact hm, fun i hi v hv ↦ ?_⟩
  rw [hs] at hi
  have : some xs[i] = some v := by simpa using hv
  obtain rfl := Option.some.inj this
  exact h i hi

/-- A level whose slots from `t` on are written. -/
theorem scalars_of_slots {d : DataMem} {p : BitVec 64} {xs : Array (Option E)} {t : Nat} {ys : List E} (h : SlotsAt d p xs) (ht : t + ys.length ≤ xs.size) (hy : ∀ i, (hi : i < ys.length) → xs[t + i]? = some (some ys[i])) :
    ∀ i, (hi : i < ys.length) → BytesAt d (off (off p (24 * t)) (24 * i)) ys[i].toBytes := fun i hi ↦ by
  have h1 := hy i hi
  rw [Array.getElem?_eq_getElem (by omega)] at h1
  have := h.2.2 (t + i) (by omega) _ (Option.some.inj h1)
  rwa [off_off, ← Nat.mul_add]

section
variable [Host] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st : MachineState} {k iz i1 i2 i3 iw full o o' Sr : Nat} {n b : Reg64} {W W' : BitVec 64 × Nat} {cur : List E}

/-- **The whole fours**: after the call of `products_into` the next level's slots from `o'` on are the products. -/
theorem into_step (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hE : AtEntry c) (hSr : Sr + 2464 ≤ c.S) (bd : Body c σ' lines own 8 st.data)
    (hpc : st.pc = Kraken.label! productsIntoLabel) (hW : W ∈ own) (hW' : W' ∈ own) (hne : W ≠ W') (hdi : reg st.data .rdi = off W.1 o) (hsi : (reg st.data .rsi).toNat = cur.length / 4 * 4) (hdx : reg st.data .rdx = off W'.1 o')
    (hcx : (reg st.data .rcx).toNat = cur.length / 4) (h1 : o + 24 * cur.length ≤ W.2) (h2 : o' + 24 * (cur.length / 4) ≤ W'.2) (hcur : ∀ i, (hi : i < cur.length) → BytesAt st.data.dmem (off (off W.1 o) (24 * i)) cur[i].toBytes) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ Body c σ' lines own 0 st'.data ∧ ScalarsAt st'.data.dmem (off W'.1 o') (cur.length / 4) (padAt cur) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (off W'.1 o') (24 * (cur.length / 4)) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      FrSame c.m0 2456 (2456 + 8 + 64) [] st.data.dmem st'.data.dmem) st := by
  let cu := cur.take (cur.length / 4 * 4)
  have hl : cu.length = cur.length / 4 * 4 := by simp [cu]; omega
  have hq : cu.length / 4 = cur.length / 4 := by omega
  have hc : EsAt st.data.dmem (off W.1 o) cu := es_of_scalars (part_sub bd hW (by omega)).1 fun i hi ↦ by
    have := hcur i (by omega)
    rwa [show cu[i] = cur[i] from List.getElem_take]
  refine (into_call hpi hE hSr bd hpc hW hW' hne (cur := cu) hdi (by rw [hl]; exact hsi) hdx (by rw [hq]; exact hcx) (by omega) (by omega) hc).mono fun st' ⟨p1, p2, p3, p4, p5, p6⟩ ↦ ?_
  rw [hq] at p5
  refine ⟨p1, p2, ?_, p4, p5, p6⟩
  have hz : (mulPairsA (mulPairsA cu.toArray)).toList.length = cur.length / 4 := by
    rw [Array.length_toList, ProverAsm.Model.Gkr.size_mulPairsA, ProverAsm.Model.Gkr.size_mulPairsA, List.size_toArray, hl]
    omega
  rw [← hz]
  refine scalars_of_es p3 fun i hi ↦ ?_
  have h3 := into_get cu (i := i) (by omega)
  rw [List.getElem?_eq_getElem hi] at h3
  rw [Option.some.inj h3]
  unfold padAt
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro j g1 g2
  simp [cu]

/-- **The product of what is left**, behind the whole fours. The machine is at the start of the empty product if nothing is left, else at the first product's. The word at `oc` goes to RCX. -/
theorem tail_step {oc e v : Nat} (C : Chain iz i1 i2 i3 iw n b) (C' : WrOk iw oc e b) (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (bd : Body c σ' lines own 0 st.data) (h13 : (reg st.data .r13).toNat = cur.length / 4)
    (h1 : FW c st.data 160 1 ∧ FW c st.data 168 0) (ho : FW c st.data oc v) (hoc : oc + 8 ≤ 2528) (hW : W ∈ own) (hW' : W' ∈ own) (hb : reg st.data b = off W'.1 o') (hd : o' + 24 * (cur.length / 4) + 24 ≤ W'.2) (hs : o + 24 * cur.length ≤ W.2)
    (hcur : ∀ i, (hi : i < cur.length) → BytesAt st.data.dmem (off (off W.1 o) (24 * i)) cur[i].toBytes)
    (hst : (st.pc = Host.addrOf (k + iz) ∧ cur.length % 4 = 0) ∨ (st.pc = Host.addrOf (k + i1) ∧ cur.length % 4 ≠ 0 ∧ reg st.data .rax = off (off W.1 o) (24 * (cur.length / 4 * 4)) ∧ (reg st.data n).toNat = cur.length % 4)) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + e) ∧ Body c σ' lines own 0 st1.data ∧ FrSame c.m0 2456 (2456 + 8 + 64) [] st.data.dmem st1.data.dmem ∧
      (∀ x, x = psRegion c ∨ x ∈ own → ∀ q, InRange x.1 x.2 q → ¬ InRange (off W'.1 (o' + 24 * (cur.length / 4))) 24 q → st1.data.dmem.get? q = st.data.dmem.get? q) ∧
      BytesAt st1.data.dmem (off W'.1 (o' + 24 * (cur.length / 4))) (padAt cur (cur.length / 4)).toBytes ∧ (reg st1.data .rcx).toNat = v ∧ reg st1.data .rbp = reg st.data .rbp ∧ reg st1.data b = reg st.data b ∧ Reaches st st1) st := by
  let xs := (cur.drop (4 * (cur.length / 4))).take 4
  have hxl : xs.length = cur.length % 4 := by simp [xs]; omega
  have hpp : padAt cur (cur.length / 4) = xs.foldl (· * ·) 1 := rfl
  have hxg : ∀ i, (hi : i < xs.length) → xs[i] = cur[4 * (cur.length / 4) + i]'(by omega) := fun i hi ↦ by simp [xs]
  refine (last_prod (p := off (off W.1 o) (24 * (cur.length / 4 * 4))) (xs := xs) C hp hE hS bd h13 h1 (by omega) (fun i hi ↦ ?_) ?_).bind fun st1 ⟨q1, P, q2, q3⟩ ↦ ?_
  · have := hcur (4 * (cur.length / 4) + i) (by omega)
    rw [hxg i hi, off_off, off_off]
    rw [off_off] at this
    rw [show o + 24 * (4 * (cur.length / 4) + i) = o + (24 * (cur.length / 4 * 4) + 24 * i) by omega] at this
    exact ⟨this, W, hW, _, rfl, by show _ + 24 ≤ _; omega, Nat.zero_lt_succ _⟩
  · rcases hst with ⟨h, h0⟩ | ⟨h, h0, h2, h3⟩
    · exact .inl ⟨h, List.eq_nil_of_length_eq_zero (by omega)⟩
    · exact .inr ⟨h, fun e ↦ h0 (by rw [← hxl, e]; rfl), h2, h3.trans hxl.symm⟩
  have hax : reg st1.data .rax = off W'.1 (o' + 24 * (cur.length / 4)) := by rw [q2, hb, off_off]
  have hr : OwnPart own (off W'.1 (o' + 24 * (cur.length / 4)), 24) := ⟨W', hW', _, rfl, hd, Nat.zero_lt_succ _⟩
  refine (last_write C' hp hE hS P.body q1 hax hr P.acc (P.stay.fw ho rfl hoc)).mono fun st2 ⟨r1, K, r2, r3, r4, r5, r6⟩ ↦ ?_
  refine ⟨r1, K.body, (P.stay.fr.trans K.fr).mono rfl, fun x hx q hq hn ↦ ?_, by rw [hpp]; exact r2, r3, r4.trans P.side, r5.trans P.base, q3.trans r6⟩
  have hns := mine_stk (bs := [x]) hE P.body (fun y hy ↦ List.mem_singleton.mp hy ▸ hx) (List.mem_singleton_self x) hq
  refine (K.off q hns fun p hp' h0 r hr' ↦ ?_).trans (P.stay.own x (List.mem_cons.mpr hx) q hq)
  obtain rfl := List.mem_singleton.mp hp'
  obtain rfl := (Option.some.inj hr')
  exact hn

end

#guard_axioms into_step
#guard_axioms tail_step

end

end ProverAsm.Bus.X64.Balance.Serial
