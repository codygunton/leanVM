module

public import ProverAsm.Bus.X64.Products.Round.Step
public import ProverAsm.Bus.X64.Products.Round.WeightsWalks
public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Closure.KitLanes
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import Elf.X64.Sym.LinSound
import all ProverAsm.Contract.Bus.Lanes
import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Main
import ProverAsm.Heavy

/-!
# The next message's weights: values and lanes

- `lowS_eval`, `fromS_eval`, `highS_eval`, `bytesS_eval`: the numbers and addresses that the code computes, as numbers.
- `es_part`: some elements of a list in memory. `limb_word`: a limb of an element, as the word of a template.
- `x8_of_writes`: the 192 bytes that a turn of the copy writes are eight elements with their lanes in columns. `x8_keep`: such bytes across a step.
- `InRound.more_perm`: the other blocks of a round in another order.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open NativeRustcX64.Sym.Lin (add_apply mul_apply or_apply)
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The low coordinates of `n`: at least half of them, and at least three. -/
def lowOf (n : Nat) : Nat := max ((n + 1) / 2) (min n 3)

/-- The limb `k` of `x`, as a word. -/
def limbWord (x : E) (k : Fin 3) : BitVec 64 := (x.limb k).lane.toBitVec

end

public section

section values
theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n % 2 ^ 64) : x = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat])

theorem sub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x - BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem count_lit : ∀ k < 64, shiftCount .W64 (BitVec.ofNat 64 k) = k := by decide +kernel

theorem shl_apply (x : BitVec 64) {k : Nat} (hk : k < 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = x <<< k := by
  show BitVec.setWidth 64 ((BitVec.setWidth 64 x : BitVec 64) <<< shiftCount .W64 (BitVec.ofNat 64 k)) = _
  rw [count_lit k hk]
  simp only [BitVec.setWidth_eq]

theorem shr_apply (x : BitVec 64) {k : Nat} (hk : k < 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 k) = x >>> k := by
  show BitVec.setWidth 64 ((BitVec.setWidth 64 x : BitVec 64).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 k))) = _
  rw [count_lit k hk]
  simp only [BitVec.setWidth_eq]
  rfl

variable [Kraken.Labels] {env : Env} {r n b : Nat}

theorem leftS_eval (h20 : env.vars 20 = BitVec.ofNat 64 r) (h21 : env.vars 21 = BitVec.ofNat 64 (n + (r + 2))) : Weights.leftS.eval env = BitVec.ofNat 64 n := by
  show BinOp.apply .sub .W64 (env.vars 21) (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (env.vars 20)) = _
  rw [h20, h21, sub_apply, add_apply, ← BitVec.ofNat_add]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem minS_eval (h : Weights.leftS.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) : Weights.minS.eval env = BitVec.ofNat 64 (min n 3) := by
  show (if CmpOp.ult.apply .W64 (Weights.leftS.eval env) (BitVec.ofNat 64 3) then Weights.leftS.eval env else BitVec.ofNat 64 3) = _
  rw [h]
  cases e : CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) with
  | true =>
    have := of_decide_eq_true (cmp_ult (by omega) (by decide) e).symm
    rw [ite_eq_left rfl, Nat.min_eq_left (by omega)]
  | false =>
    have := of_decide_eq_false (cmp_ult (by omega) (by decide) e).symm
    rw [ite_eq_right (by decide), Nat.min_eq_right (by omega)]

theorem halfS_eval (h : Weights.leftS.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) : Weights.halfS.eval env = BitVec.ofNat 64 ((n + 1) / 2) := by
  show BinOp.apply .sub .W64 (Weights.leftS.eval env) (BinOp.apply .shr .W64 (Weights.leftS.eval env) (BitVec.ofNat 64 1)) = _
  rw [h, sub_apply, shr_apply _ (by decide)]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The number of the low coordinates**, as the code computes it. -/
theorem lowS_eval (h20 : env.vars 20 = BitVec.ofNat 64 r) (h21 : env.vars 21 = BitVec.ofNat 64 (n + (r + 2))) (hn : n + (r + 2) < 2 ^ 63) : Weights.lowS.eval env = BitVec.ofNat 64 (lowOf n) := by
  have h := leftS_eval h20 h21
  have h1 := minS_eval h (by omega)
  have h2 := halfS_eval h (by omega)
  show (if CmpOp.ult.apply .W64 (Weights.minS.eval env) (Weights.halfS.eval env) || CmpOp.eq.apply .W64 (Weights.minS.eval env) (Weights.halfS.eval env) then Weights.halfS.eval env else Weights.minS.eval env) = _
  rw [h1, h2]
  unfold lowOf
  cases e1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (min n 3)) (BitVec.ofNat 64 ((n + 1) / 2)) with
  | true =>
    have := of_decide_eq_true (cmp_ult (by omega) (by omega) e1).symm
    rw [ite_eq_left (by rfl), Nat.max_eq_left (by omega)]
  | false =>
    have := of_decide_eq_false (cmp_ult (by omega) (by omega) e1).symm
    cases e2 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (min n 3)) (BitVec.ofNat 64 ((n + 1) / 2)) with
    | true =>
      have := of_decide_eq_true (cmp_eq (by omega) (by omega) e2).symm
      rw [ite_eq_left (by rfl), Nat.max_eq_left (by omega)]
    | false => rw [ite_eq_right (by decide), Nat.max_eq_right (by omega)]

/-- **The address of the first coordinate that is left.** -/
theorem fromS_eval (h20 : env.vars 20 = BitVec.ofNat 64 r) : Weights.fromS.eval env = off (env.vars 22) (24 * (r + 2)) := by
  show BinOp.apply .add .W64 (env.vars 22) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (env.vars 20))
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (env.vars 20)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
  rw [h20, shl_apply _ (by decide)]
  simp only [add_apply, mul_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  refine congrArg (env.vars 22 + ·) (ofNat_of_toNat ?_)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The address of the first high coordinate.** -/
theorem highS_eval (h22 : env.vars 22 = BitVec.ofNat 64 b) : Weights.highS.eval env = off (env.vars 20) (24 * b) := by
  show BinOp.apply .add .W64 (env.vars 20) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 22) (BinOp.apply .mul .W64 (env.vars 22) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [h22]
  simp only [add_apply, mul_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  rw [show (b + b * 2) * 8 = 24 * b by omega]

theorem eightsS_eval (h25 : env.vars 25 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : Weights.eightsS.eval env = BitVec.ofNat 64 (n / 8) := by
  show BinOp.apply .shr .W64 (env.vars 25) (BitVec.ofNat 64 3) = _
  rw [h25, shr_apply _ (by decide)]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The bytes of the block for the factors eight at a time.** -/
theorem bytesS_eval (h25 : env.vars 25 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : Weights.bytesS.eval env = BitVec.ofNat 64 (192 * (n / 8)) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (Weights.eightsS.eval env) (BitVec.ofNat 64 6))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (Weights.eightsS.eval env) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 2)) = _
  rw [eightsS_eval h25 hn, shl_apply _ (by decide), add_apply, mul_apply]
  refine ofNat_of_toNat ?_
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem joinS_eval (v : Sym) : (Weights.joinS v).eval env = v.eval env := by
  show BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (v.eval env)) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (v.eval env) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = _
  rw [or_apply, shr_apply _ (by decide), shl_apply _ (by decide)]
  exact ProverAsm.Bus.X64.LayoutOf.Tail.Pairs.dw_or (v.eval env)

end values

section memory
variable {d d' : DataMem} {a : BitVec 64} {xs ys zs ws : List E} {n : Nat}

/-- **Some elements of a list in memory.** -/
theorem es_part (h : EsAt d a xs) (e : xs = ys ++ (zs ++ ws)) : EsAt d (off a (24 * ys.length)) zs := by
  subst e
  have hw := h.1
  unfold NoWrap at hw
  simp only [List.length_append] at hw
  have ha : zs ≠ [] → (off a (24 * ys.length)).toNat = a.toNat + 24 * ys.length := fun h0 ↦ toNat_add_ofNat _ _ (by have := List.length_pos_iff.mpr h0; omega)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · unfold NoWrap
    by_cases h0 : zs = []
    · subst h0
      have := (off a (24 * ys.length)).isLt
      simp only [List.length_nil]
      omega
    · rw [ha h0]; omega
  · have hl : (ys.flatMap E.toBytes).length = 24 * ys.length := ProverAsm.Bus.X64.LayoutTables.esBytes_length _
    have := h.2 (24 * ys.length + i) (by simp only [List.flatMap_append, List.length_append, hl]; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [this]
    simp only [List.flatMap_append]
    rw [Option.some_inj, List.getElem_append_right (by omega), List.getElem_append_left (by simp only [hl]; omega)]
    congr 1
    omega

/-- One element of a list in memory. -/
theorem es_one (h : EsAt d a xs) {i : Nat} (hi : i < xs.length) : EsAt d (off a (24 * i)) [xs[i]] := by
  have := es_part (ys := xs.take i) (zs := [xs[i]]) (ws := xs.drop (i + 1)) h (by rw [List.singleton_append, List.getElem_cons_drop, List.take_append_drop])
  rwa [List.length_take, Nat.min_eq_left (by omega)] at this

/-- **A limb of an element**, as the word of a template. -/
theorem limb_word {x : E} (h : EsAt d a [x]) (k : Fin 3) : ByteWord d (off a (8 * k.val)) 8 (limbWord x k) :=
  .of (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt (ProverAsm.Bus.X64.LayoutTables.esAt_limb h k)) rfl

/-- **The bytes that a turn of the copy writes**: eight elements, their lanes in columns. -/
theorem x8_of_writes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {q : BitVec 64} (hb : env.regions[2]? = some (q, 192)) {v : Nat → E}
    (hv : ∀ i < 8, ∀ k : Fin 3, env.vars (30 + (3 * i + k.val)) = limbWord (v i) k)
    (hw : ∀ h < 2, ∀ (k : Fin 3) (j : Fin 4) (t : Nat), t < 8 → findWrite 2 (96 * h + (32 * k.val + 8 * j.val + t)) S.mem = some (Weights.joinS (.var (30 + (3 * (4 * h + j.val) + k.val))), t)) :
    X8At m.dmem q v := by
  have key : ∀ h < 2, X4At m.dmem (q + BitVec.ofNat 64 (96 * h)) fun p ↦ v (4 * h + p.val) := fun h hh ↦ by
    have := ProverAsm.Bus.X64.Products.Closure.x4At_of_words (ProverAsm.Bus.X64.Products.Closure.wordsAt_of_writes hm hb (o := 96 * h) (by omega)
      (sy := fun k j ↦ Weights.joinS (.var (30 + (3 * (4 * h + j.val) + k.val)))) (hw h hh))
    convert this using 2 with p
    unfold ProverAsm.Bus.X64.Products.Closure.laneOf
    simp only [joinS_eval]
    show _ = E.ofLimbs (K.ofBitVec (env.vars _)) (K.ofBitVec (env.vars _)) (K.ofBitVec (env.vars _))
    rw [hv _ (by omega) 0, hv _ (by omega) 1, hv _ (by omega) 2]
    rfl
  constructor
  · have := key 0 (by decide)
    simpa using this
  · exact key 1 (by decide)

/-- Eight elements across a step that leaves their bytes alone. -/
theorem x8_keep {v : Nat → E} (h : X8At d a v) (hs : Ag d d' a 192) : X8At d' a v := by
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
  have hx1 := regBytes_length x.regs
  have hy1 := regBytes_length y.regs
  exact ⟨⟨x, Ag.bytes hx (hs.head (by omega)), hx'⟩, y, Ag.bytes hy (hs.part (by omega)), hy'⟩

end memory

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m : MachineData} {rw' : List (BitVec 64 × Nat)}
  {lines : Nat → BitVec 64 × Nat} {j r n : Nat} {x y : RoundState} {c : E} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {P R : Buf} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer}
  {more more' : List (BitVec 64 × Nat)}

/-- **The other blocks of a round**, in another order. -/
theorem InRound.more_perm (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0)
    (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ' lines B P R L ls m) (hp : more'.Perm more) :
    InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more' σ' lines B P R L ls m :=
  have hk := (kept_body H).mp h.walking.kept
  { h with walking := { h.walking with kept := (kept_body H).mpr (hk.perm (List.Perm.append_left _ (List.Perm.append_left _ hp))) } }

end

end

end ProverAsm.Bus.X64.Products.Round
