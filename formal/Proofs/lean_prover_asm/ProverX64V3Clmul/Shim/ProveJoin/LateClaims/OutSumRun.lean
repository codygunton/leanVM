module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutPoint
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumCuts
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumWalks
import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Runtime.Fragment
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The output claim's sum

- `NibUse`: the table of the reductions' spill, in read-only data.
- `outSum`: the sum of the first `n` products. `SumAt`: the head of the loop, `n` of them done.
- `out_sum`: 5697 to 5757, the 36 products of the table of the seven with the KECCAK table's values.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt reduceNibbles)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen own_live own_nodup own_apart inRange_lt' RoAt)
open ProverAsm.Bus.X64.ProductsInto (limbW)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **The table of the reductions' spill** is in read-only data, aligned. -/
structure NibUse [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  ro : RoAt S σ T pool wp tb cell sc blocks [] m0 [(addrOf nibL, 16)]
  bytes : BytesAt m0.dmem (addrOf nibL) reduceNibbles
  aligned : (addrOf nibL).toNat % 16 = 0

/-- **The sum of the first `n` products** of the elements of `xs` with the values of `ys` from the 43rd. -/
def outSum (xs ys : List E) (n : Nat) : E := ((List.zipWith (· * ·) xs (ys.drop 43)).take n).foldl (· + ·) 0

/-- **The scalar `z` in XMM9 and R13.** -/
structure SumIn (z : E) (m : MachineData) : Prop where
  vec : ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm9) j = if j = 0 then limbW z 0 else if j = 1 then limbW z 1 else 0
  top : reg m .r13 = limbW z 2

end

public section

theorem outSum_succ {xs ys : List E} {n : Nat} (h1 : n < xs.length) (h2 : 43 + n < ys.length) : outSum xs ys (n + 1) = outSum xs ys n + xs[n] * ys[43 + n] := by
  have hl : n < (List.zipWith (· * ·) xs (ys.drop 43)).length := by rw [List.length_zipWith, List.length_drop]; omega
  unfold outSum
  rw [List.take_succ_eq_append_getElem hl, List.foldl_append]
  simp [List.getElem_zipWith]

/-- The specification's sum. -/
theorem outSum_all {xs ys : List E} : outSum xs ys 36 = (List.zipWith (· * ·) (xs.take 36) ((ys.drop 43).take 36)).foldl (· + ·) 0 := by
  unfold outSum
  rw [List.take_zipWith]

/-! ## Values -/

/-- A scalar's words in memory. -/
theorem limb_words {d : DataMem} {p : BitVec 64} {x : E} (h : BytesAt d p x.toBytes) (j : Fin 3) : WordAt d (p + BitVec.ofNat 64 (8 * j.val)) 8 (limbW x j).toNat :=
  wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by
    have hg := ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? x j.isLt hi
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hg
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ hl, e, Sym.byteOf, Nat.pow_mul]

/-- An element of an array. -/
theorem es_item {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {i : Nat} (hi : i < xs.length) : BytesAt d (a + BitVec.ofNat 64 (24 * i)) xs[i].toBytes := fun j hj ↦ by
  have hl : xs[i].toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
  have hlt := ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes xs
  have e : xs.flatMap E.toBytes = (xs.take i).flatMap E.toBytes ++ (xs[i].toBytes ++ (xs.drop (i + 1)).flatMap E.toBytes) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hi, ← List.flatMap_append, List.take_append_drop]
  have h1 : ((xs.take i).flatMap E.toBytes).length = 24 * i := by rw [ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes, List.length_take]; congr 1; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.2 (24 * i + j) (by omega)]
  congr 1
  simp only [e]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  congr 1
  omega

/-- The scalar after a walk. -/
theorem sumIn_of [Kraken.Labels] {m : MachineData} {E : Env} {z : LeanVM.Parameters.E} {V : List Sym} {R : Sym} (hv : VecOk E V (m.zmms.get512 .mm9)) (hr : reg m .r13 = R.eval E) (h0 : (vlaneAt V 0).eval E = limbW z 0) (h1 : (vlaneAt V 1).eval E = limbW z 1)
    (h2 : R.eval E = limbW z 2) (hh : ∀ j, 2 ≤ j → vlaneAt V j = .lit 0) : SumIn z m := ⟨fun j hj ↦ by
  refine (hv j hj).trans ?_
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | j + 2 => rw [hh _ (by omega)]; rfl, hr.trans h2⟩

theorem SumIn.ok [Kraken.Labels] {m : MachineData} {z : E} (h : SumIn z m) {E : Env} {a b : Sym} (h0 : a.eval E = limbW z 0) (h1 : b.eval E = limbW z 1) : VecOk E [a, b] (m.zmms.get512 .mm9) := fun j hj ↦ by
  refine (h.vec j hj).trans ?_
  match j with
  | 0 => exact h0.symm
  | 1 => exact h1.symm
  | j + 2 => rfl

theorem sumV_high {j : Nat} (hj : 2 ≤ j) : vlaneAt sumV j = .lit 0 := by
  show vlaneAt (mkLanes 2 _) j = _
  rw [vlaneAt_mkLanes, ite_eq_right (by omega)]

theorem mask_lt {x : BitVec 64} (h : x.toNat % 16 = 0) : (x &&& BitVec.ofNat 64 15).toNat < 1 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 from rfl, h]
  decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {ws kp : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {L : List (Nat × Nat)} {d0 : DataMem} {buf vals x14 : BitVec 64} {xs ys : List E}

/-- **The loop's state** at directive `i` with the sum `z`: nothing is written from the memory `d`. -/
structure SumAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState)
    (ws : List (BitVec 64 × Nat)) (σ' : RtState) (d : DataMem) (buf vals x14 : BitVec 64) (z : E) (i : Nat) (st : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d i ws ws σ' st
  r15 : reg st.data .r15 = buf
  r12 : reg st.data .r12 = vals
  r14 : reg st.data .r14 = x14
  sum : SumIn z st.data

/-- The table of the spill in XMM8. -/
def NibIn (m : MachineData) : Prop := ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm8) j = if j = 0 then BitVec.ofNat 64 nib0 else if j = 1 then BitVec.ofNat 64 nib1 else 0

omit [Host] in
theorem nibIn_iff [Kraken.Labels] {m : MachineData} {E : Env} : VecOk E nibS (m.zmms.get512 .mm8) ↔ NibIn m := by
  have e : ∀ j, (vlaneAt nibS j).eval E = if j = 0 then BitVec.ofNat 64 nib0 else if j = 1 then BitVec.ofNat 64 nib1 else 0 := fun j ↦ match j with
    | 0 => rfl
    | 1 => rfl
    | j + 2 => rfl
  exact ⟨fun h j hj ↦ (h j hj).trans (e j), fun h j hj ↦ (h j hj).trans (e j).symm⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k)
include H hpl

local notation "At'" => SumAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 ws σ' d0 buf vals x14

/-- **One turn.** -/
theorem sum_turn {n zb : Nat} (hn : n < 36) (hb : (buf, 3072) ∈ ws) (hv : (vals, zb) ∈ ws) (hzb : 3288 ≤ zb) (hx : EsAt d0 buf xs) (hxl : xs.length = 128) (hy : EsAt d0 vals ys) (hyl : ys.length = 137)
    (h : At' (outSum xs ys n) 5701 st) (ha : reg st.data .rax = BitVec.ofNat 64 (24 * n)) (ht : NibIn st.data)
    (next : n + 1 < 36 → ∀ st', At' (outSum xs ys (n + 1)) 5701 st' → reg st'.data .rax = BitVec.ofNat 64 (24 * (n + 1)) → NibIn st'.data → Eventually (step1 Host.exe) R st')
    (cont : ∀ st', At' (outSum xs ys 36) 5757 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  obtain ⟨-, wb, -, -, -, -⟩ := own_live K hb
  obtain ⟨-, wv, -, -, -, -⟩ := own_live K hv
  have hx' : EsAt st.data.dmem buf xs := esAt_same h.here.same hb (by rw [hxl]) hx
  have hy' : EsAt st.data.dmem vals ys := esAt_same h.here.same hv (by rw [hyl]; exact hzb) hy
  have bx := es_item hx' (i := n) (by omega)
  have bv := es_item hy' (i := 43 + n) (by omega)
  have hrs : ∀ r ∈ [(buf + BitVec.ofNat 64 (24 * n), 24), (vals + BitVec.ofNat 64 (24 * (43 + n)), 24)], Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (own_seen H K hb).part (by simp only; omega) (by omega)
    · exact (own_seen H K hv).part (by simp only; omega) (by omega)
  have hne : (buf, 3072) ≠ (vals, zb) := fun e ↦ by have : 3072 = zb := congrArg Prod.snd e; omega
  have hap : Apart (buf + BitVec.ofNat 64 (24 * n)) 24 (vals + BitVec.ofNat 64 (24 * (43 + n))) 24 := by
    have h0 := own_apart K hb hv hne
    have wb' : buf.toNat + 3072 ≤ 2 ^ 64 := wb
    have wv' : vals.toNat + zb ≤ 2 ^ 64 := wv
    have e1 : (buf + BitVec.ofNat 64 (24 * n)).toNat = buf.toNat + 24 * n := toNat_add_ofNat _ _ (by omega)
    have e2 : (vals + BitVec.ofNat 64 (24 * (43 + n))).toNat = vals.toNat + 24 * (43 + n) := toNat_add_ofNat _ _ (by omega)
    unfold Apart at h0 ⊢
    simp only at h0
    omega
  let z := outSum xs ys n
  let a := xs[n]
  let b := ys[43 + n]
  let gs : List (BitVec 64) := [0, 0, buf, vals, x14, BitVec.ofNat 64 (24 * n), 0, 0, 0, 0, 0, 0, limbW a 0, limbW a 1, limbW a 2, limbW b 0, limbW b 1, limbW b 2, limbW z 0, limbW z 1, limbW z 2, 0, buf + BitVec.ofNat 64 (24 * n), vals + BitVec.ofNat 64 (24 * (43 + n))]
  have val := out_vals (cTurn.envAt k (ghosts m0 gs) st.data) z a b rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hz : z + a * b = outSum xs ys (n + 1) := (outSum_succ (by omega) (by omega)).symm
  rw [hz] at val
  have e24 : (ad (.lit 24) (.var 23)).eval (cTurn.envAt k (ghosts m0 gs) st.data) = BitVec.ofNat 64 (24 * (n + 1)) := by
    refine (ad_eval _ _ _).trans ?_
    show BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * n) = _
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  refine go H hpl K okTurn gs 0 rfl rfl h.here.pc hrs (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hap, List.pairwise_singleton _ _⟩) (.inl rfl) h.here.reach
    ⟨h.r15, h.r12, h.r14, ha, h.sum.top, trivial⟩ ⟨limb_words bx 0, limb_words bx 1, limb_words bx 2, limb_words bv 0, limb_words bv 1, limb_words bv 2, trivial⟩ rfl trivial ⟨?_, ?_, trivial⟩
    ⟨h.sum.ok rfl rfl, nibIn_iff.mpr ht, trivial⟩ ⟨trivial, trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · refine (ad_eval _ _ _).trans ?_
    show buf + BitVec.ofNat 64 (24 * n) = buf + BitVec.ofNat 64 (24 * n) + BitVec.ofInt 64 0
    exact (BitVec.add_zero _).symm
  · refine (ad_eval _ _ _).trans ?_
    show vals + BitVec.ofNat 64 (24 * n) = vals + BitVec.ofNat 64 (24 * (43 + n)) + BitVec.ofInt 64 (-1032)
    rw [show 24 * (43 + n) = 24 * n + 1032 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (vals + _), show BitVec.ofNat 64 1032 + BitVec.ofInt 64 (-1032) = 0#64 by decide, BitVec.add_zero]
  · have h1 := h.here.leaf H (fun _ h ↦ h) G1 K1 rfl rfl
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := G1.regs
    have hlast : n + 1 ≠ 36 := fun e ↦ by
      have hc : (!(lastT.eval (cTurn.envAt k (ghosts m0 gs) st.data))) = true := G1.conds.1
      rw [Bool.not_eq_true'] at hc
      have h2 := (isE_iff (t := false) hc).not.mp (by decide)
      exact h2 (e24.trans (by rw [e]; rfl))
    exact next (by omega) s1 ⟨h1, r1, r2, r3, sumIn_of G1.vregs.1 r5 val.1 val.2.1 val.2.2 fun _ hj ↦ sumV_high hj⟩ (r4.trans e24) (nibIn_iff.mp G1.vregs.2.1)
  · have h1 := h.here.leaf H (fun _ h ↦ h) G1 K1 rfl rfl
    obtain ⟨r1, r2, r3, r5, -⟩ := G1.regs
    have hlast : n + 1 = 36 := by
      have hc : (!(lastT.eval (cTurn.envAt k (ghosts m0 gs) st.data))) = false := G1.conds.1
      rw [Bool.not_eq_false'] at hc
      have h2 : BitVec.ofNat 64 (24 * (n + 1)) = BitVec.ofNat 64 864 := e24.symm.trans ((isE_iff (t := true) hc).mp rfl)
      have h3 := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega
    rw [hlast] at val
    exact cont s1 ⟨h1, r1, r2, r3, sumIn_of G1.vregs.1 r5 val.1 val.2.1 val.2.2 fun _ hj ↦ sumV_high hj⟩

/-- **The 36 products.** -/
theorem out_sum {zb : Nat} (N : NibUse S σ T pool wp tb cell sc blocks m0) (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0 5697 ws ws σ' st) (r1 : reg st.data .r15 = buf) (r2 : reg st.data .r12 = vals) (r3 : reg st.data .r14 = x14)
    (hb : (buf, 3072) ∈ ws) (hv : (vals, zb) ∈ ws) (hzb : 3288 ≤ zb) (hx : EsAt d0 buf xs) (hxl : xs.length = 128) (hy : EsAt d0 vals ys) (hyl : ys.length = 137)
    (cont : ∀ st', At' (outSum xs ys 36) 5757 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hro : (addrOf nibL, 16) ∈ [(addrOf nibL, 16)] := List.mem_singleton.mpr rfl
  have now := fun q (hq : InRange (addrOf nibL) 16 q) ↦ N.ro.now H h.kept (q := q) ⟨_, hro, hq⟩
  have word : ∀ {o v : Nat}, v < 256 ^ 8 → o + 8 ≤ 16 → (∀ i < 8, reduceNibbles[o + i]? = some (UInt8.ofNat (v / 256 ^ i))) → WordAt st.data.dmem (addrOf nibL + BitVec.ofNat 64 o) 8 v := fun {o v} hv ho hw ↦ wordAt_of_digits hv fun i hi ↦ by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp (hw i hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (now _ (inRange_lt' (by omega))).1, N.bytes _ hl, e]
  refine go_bounds H hpl h.kept okZero [addrOf nibL, 0, buf, vals, x14] 0 rfl ⟨?_, trivial⟩ h.pc (fun r hr ↦ ?_) (List.pairwise_singleton _ _) (.inl rfl) h.reach ⟨r1, r2, r3, trivial⟩
    ⟨word (o := 0) (v := nib0) (by decide) (by decide) (by decide), word (o := 8) (v := nib1) (by decide) (by decide) (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  · show ((addrOf nibL + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact mask_lt N.aligned
  · rw [List.mem_singleton.mp hr]
    exact ⟨show 0 < 16 by decide, (N.ro.off _ hro).1, fun i hi ↦ (now _ (inRange_lt' hi)).2.1, fun q hq ↦ (now q hq).2.2.2.2.2⟩
  have h1 := h.leaf H (fun _ h ↦ h) G1 K1 rfl rfl
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := G1.regs
  have key : ∀ f n, n + f = 35 → ∀ st : MachineState, At' (outSum xs ys n) 5701 st → reg st.data .rax = BitVec.ofNat 64 (24 * n) → NibIn st.data → Eventually (step1 Host.exe) R st := by
    intro f
    induction f with
    | zero => exact fun n hn st h ha ht ↦ sum_turn H hpl (by omega) hb hv hzb hx hxl hy hyl h ha ht (fun hx ↦ by omega) cont
    | succ f ih => exact fun n hn st h ha ht ↦ sum_turn H hpl (by omega) hb hv hzb hx hxl hy hyl h ha ht (fun _ st' ↦ ih (n + 1) (by omega) st') cont
  exact key 35 0 rfl s1 ⟨h1, i1, i2, i3, sumIn_of G1.vregs.1 i5 rfl rfl rfl fun j hj ↦ match j, hj with | j + 2, _ => rfl⟩ i4 (nibIn_iff.mp G1.vregs.2.1)

end

#guard_axioms outSum_all
#guard_axioms out_sum

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
