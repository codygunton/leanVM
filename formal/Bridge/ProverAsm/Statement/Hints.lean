module

public import Spec.Field

/-!
# `cpu::hints`'s `Index` and `GPow`, and `bounded_dlog`'s baby table

The model of the executor's power table (`crates/prover/lean_vm_core/src/cpu/hints.rs`) that the end
statements need to say what `bounded_dlog`'s `TABLE` holds once built (`StaticsOk`,
`Bridge.ProverAsm.StatementX64.Image`): `Index`, an open-addressing table of `(key, exponent)` slots with
linear probing and a tag byte per home slot, and `GPow`, the strides `g^(64·j)`, the powers `g^0` to
`g^63`, and two `Index`es. Each definition follows the Rust step by step; `bounded_dlog`'s table is
`GPow::dense(2^17 - 1)` (`dlogBaby`).

The definitions only. What they compute (`find` on a well-formed table returns the stored exponent,
`insert` adds one entry, `dense` announces every exponent) is proved outside the statement
(`ProverAsm.Model.Hints.Index`, `ProverAsm.Model.Hints.GPow`), as are the departures from the Rust that
no run observes: the probe loops of `find` and `insert` are bounded by the number of slots (`probe`,
`vacant`), where the Rust loops until it meets the key or an empty slot, and the growth re-inserts by
`place`, the probe without the growth check, whose check cannot fire there.
-/

namespace ProverAsm.Model.Hints

open LeanVM.Parameters

@[expose] public section

/-! ## The model -/

/-- `Index`: the slots, `(0, 0)` when empty; the tag bits by home slot; the number of keys. -/
structure Index where
  slots : Array (K × Nat)
  tags : Array UInt8
  len : Nat

/-- `Index::new`: sixteen empty slots. -/
def Index.new : Index := ⟨Array.replicate 16 (0, 0), Array.replicate 16 0, 0⟩

/-- The mix of `Index::home`: bits `32` to `63` of the lane's wrapping product by
`0x9E37_79B9_7F4A_7C15`. -/
def mix (x : K) : Nat := ((x.lane * 0x9E3779B97F4A7C15) >>> 32).toNat

/-- `Index::home` in a table of `n` slots: the home slot of `x` and its tag bit. -/
def home (n : Nat) (x : K) : Nat × UInt8 :=
  let m := mix x
  (m &&& (n - 1), (1 : UInt8) <<< ((m >>> Nat.log2 n) &&& 7).toUInt8)

/-- `Index::find`'s loop from slot `i`, for at most `fuel` slots. -/
def Index.probe (t : Index) (x : K) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    let e := t.slots[i]!
    if e.1 = 0 then none
    else if e.1 = x then some e.2
    else t.probe x fuel ((i + 1) &&& (t.slots.size - 1))

/-- `Index::find`: the tag test at the home slot, then the probe from it. -/
def Index.find (t : Index) (x : K) : Option Nat :=
  let h := home t.slots.size x
  if t.tags[h.1]! &&& h.2 = 0 then none else t.probe x t.slots.size h.1

/-- `Index::insert`'s probe from slot `i` for an empty slot, for at most `fuel` slots. -/
def Index.vacant (slots : Array (K × Nat)) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if slots[i]!.1 = 0 then i else Index.vacant slots fuel ((i + 1) &&& (slots.size - 1))

/-- `Index::insert` after its growth check: set the tag bit, store `(x, k)` in the first empty
slot from the home slot. -/
def Index.place (t : Index) (x : K) (k : Nat) : Index :=
  let h := home t.slots.size x
  let tags := t.tags.modify h.1 (· ||| h.2)
  ⟨t.slots.set! (Index.vacant t.slots t.slots.size h.1) (x, k), tags, t.len + 1⟩

/-- `Index::insert`: add `x = g^k`, which is not in the index yet; first, if the table would pass
half full, twice the slots with every key re-inserted. -/
def Index.insert (t : Index) (x : K) (k : Nat) : Index :=
  let t := if t.slots.size < 2 * (t.len + 1) then
      let n := 2 * t.slots.size
      (t.slots.filter fun e ↦ e.1 != 0).foldl (fun t e ↦ t.place e.1 e.2)
        ⟨Array.replicate n (0, 0), Array.replicate n 0, 0⟩
    else t
  t.place x k

/-! ## `GPow` -/

/-- `STRIDE`: the spacing of the coarse index and the forward strides. -/
def stride : Nat := 64

/-- `GPow`: the strides `g^(64·j)`, the powers `g^0` to `g^63`, the announced exponents and the
multiples of `64` covered, each by its power. -/
structure GPow where
  strides : Array K
  first : Array K
  index : Index
  coarse : Index

/-- `GPow::pow`: `g^k`, one product. -/
def GPow.pow (t : GPow) (k : Nat) : K := t.strides[k / stride]! * t.first[k % stride]!

/-- `GPow::extend`'s loop, `n` more strides: push `g^(64·j)` and index it in `coarse`. -/
def GPow.extendLoop (step : K) : Nat → GPow → GPow
  | 0, t => t
  | n + 1, t =>
    let j := t.strides.size
    let p := t.strides[j - 1]! * step
    GPow.extendLoop step n
      { t with strides := t.strides.push p, coarse := t.coarse.insert p (j * stride) }

/-- `GPow::extend`: the strides up to `upto / 64`, by the step `g^64` (`g_pow(STRIDE)`). -/
def GPow.extend (t : GPow) (upto : Nat) : GPow :=
  GPow.extendLoop (g ^ stride) (upto / stride + 1 - t.strides.size) t

/-- `GPow::grow_to`: cover index `upto`. -/
def GPow.growTo (t : GPow) (upto : Nat) : GPow :=
  if t.strides.size ≤ upto / stride then t.extend upto else t

/-- `GPow::new`: seeded with `g^0 = 1` in `coarse`, grown to cover `upto`, nothing announced. -/
def GPow.new (upto : Nat) : GPow :=
  GPow.growTo ⟨#[1], Array.ofFn (fun i : Fin stride ↦ g ^ i.val), Index.new,
    Index.new.insert 1 0⟩ upto

/-- `GPow::note`: announce `k`, covering it first. -/
def GPow.note (t : GPow) (k : Nat) : GPow :=
  let t := t.growTo k
  let x := t.pow k
  if (t.index.find x).isNone then { t with index := t.index.insert x k } else t

/-- `GPow::dense`: every exponent up to `upto` announced. -/
def GPow.dense (upto : Nat) : GPow := (List.range (upto + 1)).foldl GPow.note (GPow.new upto)

/-- `bounded_dlog`'s baby table, `GPow::dense(2^17 - 1)`, which its `TABLE` holds once built. -/
def dlogBaby : GPow := GPow.dense (2 ^ 17 - 1)

end

end ProverAsm.Model.Hints
