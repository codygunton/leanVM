module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Iface

/-!
# The nodes' heights

With one node detached (`LinksX`), the nodes in memory (`FNode.At`):

- `LinksX.top_above`: climbing the `parent` links from a node reaches a node of `parent` `0`
  (the root or the detached one), strictly higher when the node has a parent;
- `LinksX.at_height`: a node at each height up to the root's (an internal node has a child);
- `LinksX.height_lt`: the root's height plus one is below `2^64`: the nodes at the heights `0` to
  `H` have distinct nonzero addresses, at most `2^64 - 1` of them. The new root's
  `height + 1` (`.LBB188_344`) does not overflow.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64

set_option Elab.async false

@[expose] public section

/-- A count of the elements of a list with a stronger property is smaller, when an element has the
weaker one only. -/
theorem countP_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → ∀ {x}, x ∈ l → q x = true → p x = false →
      l.countP p < l.countP q
  | [], _, _, hx, _, _ => by cases hx
  | y :: l, h, x, hx, hq, hp => by
    have hl : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun a ha hpa => h a (List.mem_cons_of_mem _ ha) hpa
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := countP_lt (fun a ha => h a (List.mem_cons_of_mem _ ha)) hx hq hp
      have hy := h y List.mem_cons_self
      split <;> split <;> simp_all

section
variable {ns : List FNode} {root x : BitVec 64} {H : Nat}

/-- **Above every node, a node of `parent` `0`**: climbing the `parent` links, strictly higher when
the node has a parent. -/
theorem LinksX.top_above (hl : LinksX ns root H x) :
    ∀ n ∈ ns, ∃ t ∈ ns, t.p = 0 ∧ n.h ≤ t.h ∧ (n.p ≠ 0 → n.h < t.h) := by
  suffices ∀ c, ∀ n ∈ ns, ns.countP (fun m ↦ decide (n.h < m.h)) = c →
      ∃ t ∈ ns, t.p = 0 ∧ n.h ≤ t.h ∧ (n.p ≠ 0 → n.h < t.h) from
    fun n hn => this _ n hn rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n hn hc
    by_cases hp : n.p = 0
    · exact ⟨n, hn, hp, Nat.le_refl _, fun h => absurd hp h⟩
    · obtain ⟨m, hm, -, hmh, -⟩ := hl.up n hn hp
      have hlt : ns.countP (fun y ↦ decide (m.h < y.h)) < c := by
        rw [← hc]
        refine countP_lt (fun a _ ha => ?_) hm (by simp [hmh]) (by simp)
        simp only [decide_eq_true_eq] at ha ⊢
        omega
      obtain ⟨t, ht, htp, hth, -⟩ := ih _ hlt m hm rfl
      exact ⟨t, ht, htp, by omega, fun _ => by omega⟩

/-- A node of `parent` `0` at the root's address is the root: of its height. -/
theorem LinksX.root_h (hl : LinksX ns root H x) {t : FNode} (ht : t ∈ ns) (hta : t.a = root) :
    t.h = H := by
  obtain ⟨r, hr, hra, hrh, -⟩ := hl.hroot
  have : t = r := List.inj_on_of_nodup_map hl.nodup ht hr (hta.trans hra.symm)
  rw [this, hrh]

/-- **A node with a parent below a detached node's height** is below the root's height. -/
theorem LinksX.h_lt_root (hl : LinksX ns root H x) {xn : FNode} (hx : xn ∈ ns) (hxa : xn.a = x)
    {n : FNode} (hn : n ∈ ns) (hp : n.p ≠ 0) (hxh : xn.h ≤ n.h) : n.h < H := by
  obtain ⟨t, ht, htp, -, hlt⟩ := hl.top_above n hn
  rcases hl.top t ht htp with h | h
  · rw [← hl.root_h ht h]; exact hlt hp
  · have : t = xn := List.inj_on_of_nodup_map hl.nodup ht hx (h.trans hxa.symm)
    subst this
    have := hlt hp
    omega

/-- **A node at each height** up to the root's, the nodes in memory (an internal node has a child). -/
theorem LinksX.at_height (hl : LinksX ns root H x) {d : DataMem} (hat : ∀ n ∈ ns, n.At d) :
    ∀ k ≤ H, ∃ n ∈ ns, n.h = k := by
  intro k hk
  induction hd : H - k generalizing k with
  | zero =>
    obtain ⟨r, hr, -, hrh, -⟩ := hl.hroot
    exact ⟨r, hr, by omega⟩
  | succ e ih =>
    obtain ⟨m, hm, hmh⟩ := ih (k + 1) (by omega) (by omega)
    have hpos : 0 < m.h := by omega
    obtain ⟨hel, -⟩ := (hat m hm).2.2.2.2.2.2 hpos
    obtain ⟨c, hc, -, -, -, hch⟩ := hl.down m hm 0 (by omega)
    exact ⟨c, hc, by omega⟩

/-- **The root's height plus one is below `2^64`**: a node at each height `0` to `H`, their
addresses distinct and nonzero. -/
theorem LinksX.height_lt (hl : LinksX ns root H x) {d : DataMem} (hat : ∀ n ∈ ns, n.At d) :
    H + 1 < 2 ^ 64 := by
  have hex := hl.at_height hat
  let f : Nat → Nat := fun k ↦
    if hk : k ≤ H then (Classical.choose (hex k hk)).a.toNat else 0
  have hf : ∀ k (hk : k ≤ H), ∃ n ∈ ns, n.h = k ∧ f k = n.a.toNat := fun k hk =>
    ⟨_, (Classical.choose_spec (hex k hk)).1, (Classical.choose_spec (hex k hk)).2,
      by simp only [f, hk, ↓reduceDIte]⟩
  have hnd : ((List.range (H + 1)).map f).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb he => ?_) List.nodup_range
    obtain ⟨n, hn, hnh, hfa⟩ := hf a (by simp at ha; omega)
    obtain ⟨m, hm, hmh, hfb⟩ := hf b (by simp at hb; omega)
    have hae : n.a = m.a := BitVec.eq_of_toNat_eq (by rw [← hfa, ← hfb, he])
    have := List.inj_on_of_nodup_map hl.nodup hn hm hae
    rw [← hnh, ← hmh, this]
  have hsub : (List.range (H + 1)).map f ⊆ List.range' 1 (2 ^ 64 - 1) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    obtain ⟨n, hn, -, hfk⟩ := hf k (by simp at hk; omega)
    rw [List.mem_range'_1, hfk]
    have h0 : n.a.toNat ≠ 0 := fun h => hl.ne0 n hn (BitVec.eq_of_toNat_eq (by simpa using h))
    have := n.a.isLt
    omega
  have := (hnd.subperm hsub).length_le
  simp only [List.length_map, List.length_range, List.length_range'] at this
  omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
