module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.XMap
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Node

/-!
# The nodes in memory after an insert into a parent

`insOk f i L`: the map `f` of a node's bytes has the windows of an insert at `i` of `L` entries
(the keys, values and edges from `i` one slot up, the others in place, the entry's `Vec` the ghosts
`91` to `93`'s, `parent` and `parent_idx` in place). `ins_nodes`: given that map of `X`'s bytes, the
key, the edge to `R` and the length written, `R`'s and the moved children's `parent` and
`parent_idx` written, the other nodes' bytes kept, every node of `insCfg` is in memory.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- `n` bytes at `o2` are those at `o1` of the source. -/
def winOk (f : Nat → Option Src) (o1 o2 n : Nat) : Bool :=
  (List.range n).all fun t ↦ decide (f (o2 + t) = some (.old (o1 + t)))

/-- `8` bytes at `o` are ghost `j`'s. -/
def vrOk (f : Nat → Option Src) (o j : Nat) : Bool :=
  (List.range 8).all fun t ↦ decide (f (o + t) = some (.vr j t))

/-- **The windows of an insert** at `i` of `L` entries. -/
def insOk (f : Nat → Option Src) (i L : Nat) : Bool :=
  (List.range i).all (fun j ↦ winOk f (8 + 8 * j) (8 + 8 * j) 8 && winOk f (96 + 24 * j) (96 + 24 * j) 24) &&
  (List.range' i (L - i)).all (fun j ↦ winOk f (8 + 8 * j) (8 + 8 * (j + 1)) 8 &&
    winOk f (96 + 24 * j) (96 + 24 * (j + 1)) 24) &&
  (List.range (i + 1)).all (fun j ↦ winOk f (368 + 8 * j) (368 + 8 * j) 8) &&
  (List.range' (i + 1) (L - i)).all (fun j ↦ winOk f (368 + 8 * j) (368 + 8 * (j + 1)) 8) &&
  vrOk f (96 + 24 * i) 91 && vrOk f (104 + 24 * i) 92 && vrOk f (112 + 24 * i) 93 &&
  winOk f 0 0 8 && winOk f 360 360 2

theorem winOk_spec {f : Nat → Option Src} {o1 o2 n : Nat} (h : winOk f o1 o2 n = true) :
    ∀ t < n, f (o2 + t) = some (.old (o1 + t)) := fun t ht => by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa using this

theorem vrOk_spec {f : Nat → Option Src} {o j : Nat} (h : vrOk f o j = true) :
    ∀ t < 8, f (o + t) = some (.vr j t) := fun t ht => by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa using this

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {X R : FNode}
  {g : Nat → BitVec 64} {d0 d d' : DataMem} {i L : Nat}

/-- A node's `parent` and `parent_idx` rewritten in `d'`, its other bytes `d0`'s. -/
theorem FNode.At.reparent {n : FNode} (h : n.At d0)
    (hk : ∀ t < n.size, (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨
      d'.get? (n.a + BitVec.ofNat 64 t) = d0.get? (n.a + BitVec.ofNat 64 t))
    {p : BitVec 64} {pi : Nat} (hp : UsizeAt d' n.a p.toNat)
    (hpi : WordAt d' (off n.a 360) 2 pi) : ({ n with p := p, pi := pi } : FNode).At d' :=
  h.setParent (fun t ht h8 ht2 => (hk t ht).resolve_left (by omega)) hp fun _ => hpi

/-- **The nodes after an insert, in memory.** -/
theorem ins_nodes (hl : LinksD ns root H D) (hat : ∀ m ∈ ns, m.At d0) (hX : X ∈ ns) (hR : R ∈ ns)
    (hRX : R.a ≠ X.a) (hXL : X.vals.length = L) (hiL : i ≤ L) (hL : L < 11) (hXh : 0 < X.h)
    (hag : ∀ m ∈ ns, m.a ≠ X.a → AgreeBlks [(m.a, m.size)] d0 d)
    {f : Nat → Option Src} (hmap : XMap g d0 d' X.a X.a f) (hok : insOk f i L = true)
    (hkey : UsizeAt d' (off X.a (8 + 8 * i)) (g 94).toNat) (hlen : WordAt d' (off X.a 362) 2 (L + 1))
    (hedge : UsizeAt d' (off X.a (368 + 8 * (i + 1))) R.a.toNat)
    (hle : (g 93).toNat ≤ (g 91).toNat) (hcap : (g 91).toNat < 2 ^ 63)
    (hRk : ∀ t < R.size, (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨
      d'.get? (R.a + BitVec.ofNat 64 t) = d.get? (R.a + BitVec.ofNat 64 t))
    (hRp : UsizeAt d' R.a X.a.toNat) (hRpi : WordAt d' (off R.a 360) 2 (i + 1))
    (hch : ∀ c ∈ ns, c.p = X.a → i + 1 ≤ c.pi →
      (∀ t < c.size, (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨
        d'.get? (c.a + BitVec.ofNat 64 t) = d.get? (c.a + BitVec.ofNat 64 t)) ∧
      UsizeAt d' c.a X.a.toNat ∧ WordAt d' (off c.a 360) 2 (c.pi + 1))
    (hoth : ∀ m ∈ ns, m.a ≠ X.a → m.a ≠ R.a → ¬(m.p = X.a ∧ i + 1 ≤ m.pi) →
      AgreeBlks [(m.a, m.size)] d d') :
    ∀ m ∈ insCfg ns X i ((g 94).toNat, (g 91).toNat, (g 92).toNat, (g 93).toNat) R.a,
      m.At d' := by
  simp only [insOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_range'_1] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, helo⟩, hehi⟩, hv1⟩, hv2⟩, hv3⟩, hp0⟩, hpi0⟩ := hok
  have hwin : ∀ {o1 o2 n : Nat}, o2 + n ≤ 464 → winOk f o1 o2 n = true → ∀ t < n,
      d'.get? (X.a + BitVec.ofNat 64 (o2 + t)) = d0.get? (X.a + BitVec.ofNat 64 (o1 + t)) :=
    fun hn h => hmap.win hn (winOk_spec h)
  -- the kept bytes of a node other than `X`, from `d0`
  have hkept : ∀ m ∈ ns, m.a ≠ X.a → ∀ t < m.size,
      (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨ d'.get? (m.a + BitVec.ofNat 64 t) = d.get? (m.a + BitVec.ofNat 64 t) →
      (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨ d'.get? (m.a + BitVec.ofNat 64 t) = d0.get? (m.a + BitVec.ofNat 64 t) := by
    intro m hm hmX t ht h
    exact h.imp_right fun h => h.trans (hag m hm hmX _ (List.mem_singleton_self _) t ht)
  refine insCfg_at hl hX hR hat (fun m hm h1 h2 h3 => fun b hb t ht => ?_) ?_ ?_ ?_
  · rw [List.mem_singleton] at hb
    subst hb
    exact (hoth m hm h1 h2 h3 _ (List.mem_singleton_self _) t ht).trans
      (hag m hm h1 _ (List.mem_singleton_self _) t ht)
  · -- `X`
    have hXat := hat X hX
    refine hXat.ins hXh (by omega) (by omega) (by rw [hXL]; exact hlen) ?_ ?_ (fun j hj => ?_)
      (fun j hj => ?_) (fun j h1 h2 => ?_) (fun j h1 h2 => ?_) (fun j hj => ?_)
      (fun j h1 h2 => ?_) hkey (hmap.usize_vr (by omega) (by omega) (vrOk_spec hv1))
      (hmap.usize_vr (by omega) (by omega) (vrOk_spec hv2))
      (hmap.usize_vr (by omega) (by omega) (vrOk_spec hv3)) hle hcap hedge
    · have := usize_xmap hmap (o1 := 0) (o2 := 0) (by omega) (winOk_spec hp0)
        (by simpa [off] using hXat.2.2.1)
      simpa [off] using this
    · intro hp
      exact word_win (hXat.2.2.2.1 hp) fun t h1 h2 => by
        have := hwin (by omega) hpi0 (t - 360) (by omega)
        rwa [show 360 + (t - 360) = t by omega] at this
    · exact hwin (by omega) (hlo j hj).1
    · exact hwin (by omega) (hlo j hj).2
    · rw [hXL] at h2; exact hwin (by omega) (hhi j ⟨h1, by omega⟩).1
    · rw [hXL] at h2; exact hwin (by omega) (hhi j ⟨h1, by omega⟩).2
    · exact hwin (by omega) (helo j (by omega))
    · rw [hXL] at h2; exact hwin (by omega) (hehi j ⟨h1, by omega⟩)
  · -- `R`
    exact FNode.At.reparent (hat R hR) (fun t ht => hkept R hR hRX t ht (hRk t ht)) hRp hRpi
  · -- the moved children
    intro m hm h1 h2 hmp hmpi
    obtain ⟨hk, hp, hpi⟩ := hch m hm hmp hmpi
    have := FNode.At.reparent (hat m hm) (fun t ht => hkept m hm h1 t ht (hk t ht)) hp hpi
    rwa [← hmp] at this

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
