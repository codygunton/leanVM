module

public import ProverAsm.Bus.X64.Products.BL.Loop
public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Spec
public import ProverAsm.Runtime.Sites.NextLevelSite

/-!
# `gkr::prove_products_with`: `BL`'s `next_level` dispatch (directives 704 to 853)

- `Callees.nextLevelJob`: `next_level`'s job's contract (`NextLevelJobSpec`), which `nextLevelJob_spec`
  proves from `products_into`'s and `memcpy`'s with the trampoline placed;
- `dispView`: the chunks' view the closure's environment holds (`envW`, from the local area `L`):
  `next` the destination, `512` the width, the full rows the length, the chain to the current level;
  `dispView_ok`: `NextLevelJobSpec`'s hypotheses on it (`NextOk`); `dispView_inv`: the job's
  invariant (`NextInv`) from the words in place on the stack, the destination mapped and apart from
  the stack, the level's scalars and the constants;
- `known_usize`: a word a cut knows in its local area (region 8, ghost 24).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **`next_level`'s job's contract** from the callees': `products_into`'s and `memcpy`'s, each on a
stack below the trampoline's frame within the jobs' (`nextLevelJob_spec`), the trampoline placed. -/
theorem _root_.ProverAsm.Bus.X64.Products.Callees.nextLevelJob [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Bus.NextLevelClosure0Closure0.code k) {R enc rt F X cell dtp}
    (h : Callees R enc rt F X cell dtp) (hpi : F.productsInto + 12376 ≤ F.job)
    (hm : F.memcpy + 12376 ≤ F.job) : NextLevelJobSpec rt F.job dtp cell :=
  NextLevelTramp.nextLevelJob_spec hp h.productsInto h.memcpy hpi hm rt dtp cell

/-- **The dispatch's chunks' view** (`envW`) from the local area `L`: the job's data at `L + 992`,
holding `w0 = L + 2336`, whose word 8 is the view `v = L + 1808` (the destination `dst`, the width
`512`, the length `len`); the chain `w0 → L + 2944 → L + 1728`, the current level's pointer `cp` and
length `n` there. -/
def dispView (L dst : BitVec 64) (len : Nat) (cp : BitVec 64) (n : Nat) : ChunksView :=
  { data := off L 992, w0 := off L 2336, v := off L 1808, dst := dst, width := 512, len := len,
    chain := [(off L 2336, (off L 2944).toNat), (off L 2944, (off L 1728).toNat), (off L 1728, cp.toNat),
      (off (off L 1728) 8, n)] }

/-- **`NextLevelJobSpec`'s hypotheses** on the dispatch's view of the level `cur`, its full rows the
length. -/
theorem dispView_ok [Kraken.Labels] {L dst cp : BitVec 64} {cur : List E} {inputs : BitVec 64 → Prop}
    (hnw : NoWrap (off L 1728) 16) (hro : ∀ p, inputs p → ¬RodataBytes p) (hal : dst.toNat % 8 = 0)
    (hsmall : 24 * cur.length < 2 ^ 63) :
    NextOk (dispView L dst (cur.length / 4) cp cur.length) (off L 2944) (off L 1728) cp cur inputs :=
  ⟨rfl, hnw, hro, rfl, hal, rfl, hsmall⟩

/-- **The job's invariant at the dispatch** (`NextInv`, its inputs the level's scalars): the view's
words in place, each in the stack `Stk`, which misses the destination; the destination mapped and
ending below `2^64` (`hend`: every live block does, user decision 5); `w0`'s and `v`'s words not
wrapping around; the constants in place; the level at `cp`; the destination apart from the level's
scalars and the constants. -/
theorem dispView_inv [Kraken.Labels] {d : DataMem} {L dst cp : BitVec 64} {cur : List E} {len : Nat}
    {Stk : BitVec 64 → Prop}
    (hw : ∀ w ∈ (dispView L dst len cp cur.length).words,
      WordAt d w.1 8 w.2 ∧ w.1.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, Stk (w.1 + BitVec.ofNat 64 i))
    (hS : ∀ x, Stk x → ¬InRange dst (24 * len) x)
    (hmap : Mapped d dst (24 * len)) (hend : dst.toNat + 24 * len < 2 ^ 64)
    (hw0 : NoWrap (off L 2336) 16) (hv : NoWrap (off L 1808) 24) (hrod : RodataIn d) (hes : EsAt d cp cur)
    (hap : ∀ p, InRange cp (24 * cur.length) p ∨ RodataBytes p → ¬InRange dst (24 * len) p) :
    NextInv (dispView L dst len cp cur.length) cp cur (InRange cp (24 * cur.length)) d :=
  ⟨⟨fun w hw' => ⟨(hw w hw').1, (hw w hw').2.1, fun i hi => hS _ ((hw w hw').2.2 i hi)⟩, hmap, hend,
      show (0 : Nat) < 512 by decide, hw0, hv⟩,
    hrod, reads_esAt hes, hap⟩

/-- **A word a cut knows in its local area** (region 8, its base ghost 24): the word at `o` holds the
value's `usize`. -/
theorem known_usize [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st) {n : Nat}
    (h8 : c.rs[8]? = some (24, n)) {o : Nat} {v : Sym} (hw : (⟨8, o, 8, v⟩ : Write) ∈ c.words) :
    UsizeAt st.data.dmem (off (g 24) o) (v.eval (c.envAt k g st.data)).toNat :=
  usizeAt_of_bytes fun i hi => by
    have := hA.m.known _ hw i hi
    rw [Env.base_eq (R.regions_some h8 : (c.regions g)[8]? = some (g 24, n))] at this
    rw [off, addr_add]
    exact this

end

end ProverAsm.Bus.X64.Products.BL
