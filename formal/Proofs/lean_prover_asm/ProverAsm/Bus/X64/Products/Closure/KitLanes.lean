module

public import ProverAsm.Contract.Bus.Callees
public import Elf.X64.Sym.Lanes
public import Elf.X64.Sym.Bytes
public import ProverAsm.Model.Gkr.Vertical.Model
public import ProverAsm.FieldE.Equiv
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage
import Common.FieldLaws
import all ProverAsm.Contract.Bus.Lanes

/-!
# The closures' lanes as words

An `F192x4` in memory (`X4At`) is twelve words: register `k`'s qword `j` at byte `32 k + 8 j`,
lane `j`'s limb `k`.

- `regBytes_get`: the bytes of three registers, qword by qword;
- `x4At_of_words`: twelve words in memory hold the `F192x4` of their lanes;
- `words_of_x4At`: an `F192x4` in memory is twelve words, its lanes their limbs; `x4At_mapped`: its
  bytes data memory;
- `wordsAt_of_writes`: a walk's writes of twelve words, at a leaf;
- `onesGroup_eq`: the identity group, register 0's words `1`, the others `0`;
- `groupAt_of_words`: sixteen blocks of twelve words hold a group (`GroupAt`), block `b` lanes
  `4 (b % 2) ..` of its vector `b / 2`;
- `sum4_of_words`, `words_of_sum4`: an unreduced `Sum4` in memory is twelve words, coefficient `c`
  the reduction of qwords `0 ^ 2` and `1 ^ 3` of register `c` (`sum4_limb`).
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldLanes
open ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Commit
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverAsm.Field.Lanes (red)

@[expose] public section

/-- The lane of the limbs `w 0 j`, `w 1 j`, `w 2 j`. -/
def laneOf (w : Fin 3 → Fin 4 → BitVec 64) (j : Fin 4) : E :=
  E.ofLimbs (K.ofBitVec (w 0 j)) (K.ofBitVec (w 1 j)) (K.ofBitVec (w 2 j))

/-- The group of sixteen blocks of words: vector `j`'s lane `p` is block `2 j + p / 4`'s lane `p % 4`. -/
def groupOf (w : Fin 16 → Fin 3 → Fin 4 → BitVec 64) : ProverAsm.Model.Gkr.Vertical.Group :=
  fun j p => laneOf (w ⟨2 * j.val + p.val / 4, by omega⟩) ⟨p.val % 4, by omega⟩

/-- Twelve words at `a`: register `k`'s qword `j` at `32 k + 8 j`. -/
def WordsAt (d : DataMem) (a : BitVec 64) (w : Fin 3 → Fin 4 → BitVec 64) : Prop :=
  ∀ (k : Fin 3) (j : Fin 4) (t : Nat), t < 8 →
    d.get? (a + BitVec.ofNat 64 (32 * k.val + 8 * j.val + t)) = some (byteOf (w k j) t)

end

public section

/-- Byte `t` of qword `j` of a 256-bit number is its byte `8 j + t`. -/
theorem byte_lane (N j t : Nat) (ht : t < 8) :
    N / 2 ^ (64 * j) % 2 ^ 64 / 2 ^ (8 * t) % 256 = N / 2 ^ (8 * (8 * j + t)) % 256 := by
  rw [show (2 : Nat) ^ 64 = 2 ^ (8 * t) * 2 ^ (64 - 8 * t) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 64 * j + 8 * t = 8 * (8 * j + t) by ring]
  exact Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ (64 - 8 * t) from
    ⟨2 ^ (64 - 8 * t - 8), by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega⟩)

/-- **The bytes of three registers, qword by qword.** -/
theorem regBytes_get (r : Fin 3 → BitVec 256) (k : Fin 3) (j : Fin 4) {t : Nat} (ht : t < 8) :
    (regBytes r)[32 * k.val + 8 * j.val + t]? = some (byteOf (lane64 (r k) j.val) t) := by
  have hb : ∀ x : BitVec 256, (Int.toBytes 32 (x.toNat : Int))[8 * j.val + t]? =
      some (byteOf (lane64 x j.val) t) := fun x => by
    rw [toBytes_getElem? 32 _ _ (by omega), byteOf_mod]
    congr 1
    rw [lane64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, byte_lane _ _ _ ht,
      ← natCast_div_mod]
    rfl
  have hl : ∀ x : BitVec 256, (Int.toBytes 32 (x.toNat : Int)).length = 32 := fun _ => Int.toBytes_length ..
  unfold regBytes
  obtain ⟨k, hk⟩ := k
  dsimp only [Fin.val_mk]
  interval_cases k
  · rw [List.append_assoc, List.getElem?_append_left (by rw [hl]; omega)]
    simpa using hb (r ⟨0, by decide⟩)
  · rw [List.append_assoc, List.getElem?_append_right (by rw [hl]; omega), hl,
      List.getElem?_append_left (by rw [hl]; omega)]
    simpa [show 32 * 1 + 8 * j.val + t - 32 = 8 * j.val + t by omega] using hb (r ⟨1, by decide⟩)
  · rw [List.getElem?_append_right (by rw [List.length_append, hl, hl]; omega), List.length_append, hl, hl]
    simpa [show 32 * 2 + 8 * j.val + t - (32 + 32) = 8 * j.val + t by omega] using hb (r ⟨2, by decide⟩)

/-- A byte index below 96, as register, qword and byte. -/
theorem idx96 {q : Nat} (hq : q < 96) :
    q = 32 * (⟨q / 32, by omega⟩ : Fin 3).val + 8 * (⟨q % 32 / 8, by omega⟩ : Fin 4).val + q % 8 := by
  simp only; omega

/-- **Twelve words in memory hold the `F192x4` of their lanes.** -/
theorem x4At_of_words {d : DataMem} {a : BitVec 64} {w : Fin 3 → Fin 4 → BitVec 64} (h : WordsAt d a w) :
    X4At d a (laneOf w) := by
  let r : Fin 3 → BitVec 256 := fun k => BitVec.ofLanes .W256 .W64 (fun i => w k ⟨i.val, i.isLt⟩) (by decide)
  have hr : ∀ k (j : Fin 4), lane64 (r k) j.val = w k j := fun k j =>
    lane64_ofLanes .W256 _ (by decide) (j := j.val) j.isLt
  refine ⟨⟨r⟩, fun q hq => ?_, fun j => ?_⟩
  · change q < (regBytes r).length at hq
    change d.get? (a + BitVec.ofNat 64 q) = some (regBytes r)[q]
    rw [regBytes_length] at hq
    have e := idx96 hq
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, e, regBytes_get r _ _ (Nat.mod_lt _ (by decide)), hr,
      ← h _ _ _ (Nat.mod_lt _ (by decide)), ← e]
  · show E.ofLimbs (K.ofBitVec ((r 0).lane 64 j)) (K.ofBitVec ((r 1).lane 64 j)) (K.ofBitVec ((r 2).lane 64 j)) = _
    rw [← lane64_eq_lane, ← lane64_eq_lane, ← lane64_eq_lane, hr, hr, hr]
    rfl

/-- **An `F192x4` in memory is twelve words**, its lanes their limbs. -/
theorem words_of_x4At {d : DataMem} {a : BitVec 64} {v : Fin 4 → E} (h : X4At d a v) :
    ∃ w : Fin 3 → Fin 4 → BitVec 64, WordsAt d a w ∧ laneOf w = v := by
  obtain ⟨x, hb, hx⟩ := h
  refine ⟨fun k j => lane64 (x.regs k) j.val, fun k j t ht => ?_, funext fun j => ?_⟩
  · have hq : 32 * k.val + 8 * j.val + t < (regBytes x.regs).length := by
      rw [regBytes_length]; omega
    rw [hb _ hq, ← Option.some_inj.mpr rfl, ← List.getElem?_eq_getElem, regBytes_get _ _ _ ht]
  · rw [← hx j]
    show _ = E.ofLimbs (K.ofBitVec ((x.regs 0).lane 64 j)) (K.ofBitVec ((x.regs 1).lane 64 j))
      (K.ofBitVec ((x.regs 2).lane 64 j))
    rfl

/-- **An `F192x4`'s 96 bytes are data memory.** -/
theorem x4At_mapped {d : DataMem} {a : BitVec 64} {v : Fin 4 → E} (h : X4At d a v) : Mapped d a 96 := by
  obtain ⟨x, hb, -⟩ := h
  intro j hj
  rw [hb j (by rw [regBytes_length]; omega)]
  rfl

/-- **The identity group**: in each block, register 0's words `1`, the others `0`. -/
theorem onesGroup_eq :
    ProverAsm.Model.Gkr.Vertical.onesGroup = groupOf fun _ k _ => if k.val = 0 then 1#64 else 0#64 := by
  funext j p
  show (1 : E) = E.ofLimbs (K.ofBitVec 1#64) (K.ofBitVec 0#64) (K.ofBitVec 0#64)
  rw [E.one_def]
  rfl

/-- **A walk's writes of twelve words** (`findWrite`, register `k`'s qword `j` at `o + 32 k + 8 j` of
region `r`): the words at the leaf. -/
theorem wordsAt_of_writes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r n o : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) (hn : o + 96 ≤ n)
    {sy : Fin 3 → Fin 4 → Sym}
    (hfw : ∀ (k : Fin 3) (j : Fin 4) (t : Nat), t < 8 →
      findWrite r (o + (32 * k.val + 8 * j.val + t)) S.mem = some (sy k j, t)) :
    WordsAt m.dmem (b + BitVec.ofNat 64 o) fun k j => (sy k j).eval env := by
  intro k j t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb _ (by omega)]
  unfold memByte
  rw [hfw k j t ht]

/-- **Sixteen blocks of twelve words hold a group**, block `b` at `96 b`. -/
theorem groupAt_of_words {d : DataMem} {a : BitVec 64} {w : Fin 16 → Fin 3 → Fin 4 → BitVec 64}
    (h : ∀ b : Fin 16, WordsAt d (a + BitVec.ofNat 64 (96 * b.val)) (w b)) :
    GroupAt d a (some (groupOf w)) := by
  intro j
  constructor
  · have hx := x4At_of_words (h ⟨2 * j.val, by omega⟩)
    rw [show 96 * (2 * j.val) = 192 * j.val by ring] at hx
    convert hx using 2 with p
    simp only [show p.val < 8 by omega, ↓reduceDIte, groupOf]
    congr 2 <;> (try apply Fin.ext) <;> simp
  · have hx := x4At_of_words (h ⟨2 * j.val + 1, by omega⟩)
    rw [show 96 * (2 * j.val + 1) = 192 * j.val + 96 by ring, BitVec.ofNat_add, ← BitVec.add_assoc] at hx
    convert hx using 2 with p
    simp only [show 4 + p.val < 8 by omega, ↓reduceDIte, groupOf]
    congr 2 <;> (try apply Fin.ext) <;> simp

/-- An element is its three limbs' words. -/
theorem E_eq_of_lwk {x y : E} (h : ∀ c : Fin 3, lwk c.val x = lwk c.val y) : x = y := by
  have hl : ∀ c : Fin 3, x.limb c = y.limb c := fun c => by
    have := h c
    rw [lwk_eq c.isLt, lwk_eq c.isLt] at this
    rw [← K.ofBitVec_toBitVec (x.limb c), ← K.ofBitVec_toBitVec (y.limb c)]
    exact congrArg K.ofBitVec this
  obtain ⟨a0, a1, a2⟩ := x
  obtain ⟨b0, b1, b2⟩ := y
  rw [show a0 = b0 from hl 0, show a1 = b1 from hl 1, show a2 = b2 from hl 2]

/-- **A `Sum4`'s reduced limb `c`**: the reduction of qwords `0 ^ 2` and `1 ^ 3` of register `c`. -/
theorem sum4_limb (r : Fin 3 → BitVec 256) (c : Fin 3) :
    lwk c.val (Sum4.reduce ⟨r⟩) =
      red (lane64 (r c) 0 ^^^ lane64 (r c) 2) (lane64 (r c) 1 ^^^ lane64 (r c) 3) := by
  have hp : ∀ x : BitVec 256, ∀ j : Nat, j < 2 →
      ((x.lane 128 0 ^^^ x.lane 128 1).lane 64 j) = x.lane 64 j ^^^ x.lane 64 (2 + j) := fun x j hj => by
    rw [ProverAsm.Lanes.lane_xor, show (128 : Nat) = 64 * 2 from rfl, lane_lane _ _ _ _ _ hj,
      lane_lane _ _ _ _ _ hj, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rw [lwk_eq c.isLt]
  show ((F192Unreduced.reduce fun k => (r k).lane 128 0 ^^^ (r k).lane 128 1).limb c).lane.toBitVec = _
  unfold F192Unreduced.reduce
  have e : ∀ k : Fin 3, ((toK ((r k).lane 128 0 ^^^ (r k).lane 128 1)).lane.toBitVec) =
      red (lane64 (r k) 0 ^^^ lane64 (r k) 2) (lane64 (r k) 1 ^^^ lane64 (r k) 3) := fun k => by
    show ProverAsm.Field.reduce _ = _
    rw [ProverAsm.FieldE.reduce_eq_lanes, hp _ 0 (by decide), hp _ 1 (by decide),
      ProverAsm.Field.reduceHalves_eq]
    rfl
  match c with
  | 0 => exact e 0
  | 1 => exact e 1
  | 2 => exact e 2

/-- **Twelve words in memory hold a `Sum4` reducing to `x`** when each coefficient's qwords reduce to
`x`'s limb. -/
theorem sum4_of_words {d : DataMem} {a : BitVec 64} {w : Fin 3 → Fin 4 → BitVec 64} (h : WordsAt d a w)
    {x : E} (hx : ∀ c : Fin 3, red (w c 0 ^^^ w c 2) (w c 1 ^^^ w c 3) = lwk c.val x) :
    Sum4At d a x := by
  let r : Fin 3 → BitVec 256 := fun k => BitVec.ofLanes .W256 .W64 (fun i => w k ⟨i.val, i.isLt⟩) (by decide)
  have hr : ∀ k (j : Fin 4), lane64 (r k) j.val = w k j := fun k j =>
    lane64_ofLanes .W256 _ (by decide) (j := j.val) j.isLt
  refine ⟨⟨r⟩, fun q hq => ?_, E_eq_of_lwk fun c => ?_⟩
  · change q < (regBytes r).length at hq
    change d.get? (a + BitVec.ofNat 64 q) = some (regBytes r)[q]
    rw [regBytes_length] at hq
    have e := idx96 hq
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, e, regBytes_get r _ _ (Nat.mod_lt _ (by decide)), hr,
      ← h _ _ _ (Nat.mod_lt _ (by decide)), ← e]
  · rw [sum4_limb, ← hx c, ← hr c 0, ← hr c 1, ← hr c 2, ← hr c 3]
    rfl

/-- **A `Sum4` in memory reducing to `x` is twelve words** whose qwords reduce to `x`'s limbs. -/
theorem words_of_sum4 {d : DataMem} {a : BitVec 64} {x : E}
    (h : Sum4At d a x) :
    ∃ w : Fin 3 → Fin 4 → BitVec 64, WordsAt d a w ∧
      ∀ c : Fin 3, red (w c 0 ^^^ w c 2) (w c 1 ^^^ w c 3) = lwk c.val x := by
  obtain ⟨s, hb, hs⟩ := h
  refine ⟨fun k j => lane64 (s.regs k) j.val, fun k j t ht => ?_, fun c => ?_⟩
  · have hq : 32 * k.val + 8 * j.val + t < (regBytes s.regs).length := by
      rw [regBytes_length]; omega
    rw [hb _ hq, ← Option.some_inj.mpr rfl, ← List.getElem?_eq_getElem, regBytes_get _ _ _ ht]
  · rw [← hs, sum4_limb]
    rfl

/-- **An `F192x4` in memory, byte by byte**: lane `i`'s limb `m` at `32 m + 8 i`. -/
theorem x4At_byte {d : DataMem} {a : BitVec 64} {v : Fin 4 → E} (h : X4At d a v) {m i t : Nat}
    (hm : m < 3) (hi : i < 4) (ht : t < 8) :
    d.get? (a + BitVec.ofNat 64 (32 * m + 8 * i + t)) = some (byteOf (lwk m (v ⟨i, hi⟩)) t) := by
  obtain ⟨w, hwd, hl⟩ := words_of_x4At h
  rw [hwd ⟨m, hm⟩ ⟨i, hi⟩ t ht, ← hl, lwk_eq hm]
  congr 2
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> rfl

end

end ProverAsm.Bus.X64.Products.Closure
