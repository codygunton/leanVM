module

public import ProverAsm.Bus.X64.Products.LayerVecs.Kit

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: what the edges share

`fresh_hdr`: a header new at an edge (a region of up to 24 bytes, read-only, the frame the only
writable region) meets `Fresh2`. `nextX`: a leaf at a cut with no heap part. `hal_hdr`: the aliases
of tree `t`'s header. `blk_succ_of`, `free_live`: one block more, given back by `free`.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## Region bases -/

section
variable [Host]

omit [Host] in
theorem regions_rs {c : Cut2} {g : Nat → BitVec 64} {r x n : Nat} (h : c.rs[r]? = some (x, n)) :
    (c.regions g)[r]? = some (g x, n) := by
  rw [Cut.regions_get, h]; rfl

theorem base_rs {c : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {r x n : Nat}
    (h : c.rs[r]? = some (x, n)) : (c.envAt k g d).base r = g x :=
  Env.base_eq (env := c.envAt k g d) (regions_rs h)

/-- The aliases of tree `t`'s header: its words through RBX (region 1, base `L`). -/
theorem hal_hdr {t : Nat} (ht : t < 3) {env : Env} {L : BitVec 64} (h1 : env.base 1 = L)
    (h3 : 0 < t → env.base 3 = off L (24 * t)) :
    ∀ q ∈ hdrAl t, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  match t, ht with
  | 0, _ => cases hq
  | 1, _ =>
    have e := h3 (by decide)
    obtain rfl | rfl | rfl : q = _ ∨ q = _ ∨ q = _ := by simpa [hdrAl] using hq
    all_goals
      (show env.base 1 + _ = env.base 3 + _; rw [h1, e, off]; bv_omega)
  | 2, _ =>
    have e := h3 (by decide)
    obtain rfl | rfl | rfl : q = _ ∨ q = _ ∨ q = _ := by simpa [hdrAl] using hq
    all_goals
      (show env.base 1 + _ = env.base 3 + _; rw [h1, e, off]; bv_omega)

end

/-! ## A header new at an edge -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- **A header new at an edge**: region `p` of `B`, its last, read-only, base ghost `x` the header's
address. -/
theorem fresh_hdr (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {kx idx : Nat}
    {a : BitVec 64} {n : Nat} (h : (hsOf m0)[idx]? = some (a, n)) (hkx : kx ≤ idx + 1) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem) {p x sz : Nat}
    (hlen : B.rs.length = p + 1) (hrp : B.rs[p]? = some (x, sz)) (hsz : sz ≤ 24) (hx : g' x = a)
    (hro : (B.ro.contains p && (List.range B.rs.length).all fun r => r == 0 || B.ro.contains r) = true)
    (h0 : B.rs[0]? = some (17, 56)) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) (hborn : B.born = []) :
    Fresh2 m0 d (OutF σ0 S 48 m0 (Xk (hsOf m0) vs kx)) B g' p := by
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at hro
  obtain ⟨hrop, hall⟩ := hro
  obtain ⟨-, -, -, hmap, ⟨hnw, hap⟩, -⟩ := pre_hdr hpre h
  have hS0 := (stack_facts (pre_rt hpre)).1
  intro r hr b n' hb
  have hr' : r = p := by have := regions_lt (B := B.toCut) hb; omega
  subst hr'
  rw [regions_rs hrp, hx] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [toNat_sub_ofNat hS0] at hap
  refine ⟨fun i hi => hk _ (hmap i (by omega)), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ i hi => (hdr_mine hpre h hkx (by omega)).not_out (pre_rt hpre), fun hb => by rw [hborn] at hb; cases hb⟩
  have h20 : r2 = 0 := by
    rcases hro2 with h | h
    · exact absurd hrop h
    · rcases hall r2 (regions_lt (B := B.toCut) hb2) with h' | h'
      · exact h'
      · exact absurd h' h
  subst h20
  rw [regions_rs h0, h17] at hb2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
  unfold Apart
  rw [toNat_sub_ofNat (by omega)]
  omega

/-- **A leaf at a cut**, no heap part, the frame covered. -/
theorem nextX {kx : Nat} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : AtX k σ0 S vs m0 kx A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p Sy lim = true)
    (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs kx)) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    AtX k σ0 S vs m0 kx B P' (gOf σ (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok hfr hal (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) fun h => h.elim) hP

end

/-! ## The blocks given back -/

section
variable {vs : List VecHdr} {m0 : MachineData}

theorem blk_succ_of {idx : Nat} {a : BitVec 64} {n : Nat} {v : VecHdr} (h : (hsOf m0)[idx]? = some (a, n))
    (hv : vs[idx]? = some v) : blk (hsOf m0) vs (idx + 1) = blk (hsOf m0) vs idx ++ v.block n := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hv
  rw [blk_succ _ _ h1 h3, h2, h4]

theorem blk_skip {idx : Nat} {a : BitVec 64} {n : Nat} {v : VecHdr} (h : (hsOf m0)[idx]? = some (a, n))
    (hv : vs[idx]? = some v) (h0 : v.cap = 0) : blk (hsOf m0) vs (idx + 1) = blk (hsOf m0) vs idx := by
  rw [blk_succ_of h hv]
  simp [VecHdr.block, h0]

/-- A block not yet given back is none of those given back. -/
theorem not_mem_blk {l1 l2 : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hp : (l1 ++ b :: l2).Pairwise fun x y => Apart x.1 x.2 y.1 y.2) (hb : 0 < b.2) : b ∉ l1 := fun h => by
  have := List.pairwise_append.mp hp
  have := this.2.2 b h b List.mem_cons_self
  unfold Apart at this
  omega

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- **Header `idx`'s block is live** at `σ`, the blocks of the headers before it given back. -/
theorem blk_live (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {idx : Nat} {a : BitVec 64} {n : Nat}
    {v : VecHdr} (h : (hsOf m0)[idx]? = some (a, n)) (hv : vs[idx]? = some v) {σ : RtState}
    (hl : σ0.live.Perm (blk (hsOf m0) vs idx ++ σ.live)) {b : BitVec 64 × Nat} (hb : b ∈ v.block n)
    (hpos : 0 < b.2) : b ∈ σ.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
  have hb1 : b ∈ blk (hsOf m0) vs (idx + 1) := by
    rw [blk_succ_of h hv]
    exact List.mem_append_right _ hb
  have hm : b ∈ vecBlocks (hsOf m0) vs := blk_vec _ _ _ hb1
  obtain ⟨hlive, hmap, hnw⟩ := pre_live hpre b hm
  refine ⟨?_, hmap, hnw⟩
  have hsplit := vecBlocks_split (hsOf m0) vs (idx + 1)
  rw [blk_succ_of h hv] at hsplit
  have hpw := (List.pairwise_cons.mp (pre_disj hpre).2).2
  rw [hsplit] at hpw
  have hp2 := List.pairwise_append.mp (List.pairwise_append.mp hpw).1
  have hnot : b ∉ blk (hsOf m0) vs idx := fun hx => by
    have := hp2.2.2 b hx b hb
    unfold Apart at this
    omega
  have := hl.mem_iff.mp hlive
  rcases List.mem_append.mp this with h' | h'
  · exact absurd h' hnot
  · exact h'

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
