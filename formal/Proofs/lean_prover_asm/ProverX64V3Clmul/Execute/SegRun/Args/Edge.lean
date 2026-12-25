module

public import ProverX64V3Clmul.Execute.SegRun.Args.HeadStep

/-!
# `Prediction::args` (x86-64): edges into cuts with windows in the table's block

- `blkEdge`: an edge into a cut whose windows all lie in the function's blocks (or that has none): `At2.step7` with the
  windows' facts;
- `lim0_ok`: the frame's range as `blkEdge` takes a leaf's writes;
- `Tbl.small`: the table's numbers are small, its block being memory;
- `ctrl_win`, `bucket_win`: the control bytes' and the buckets' windows; `ofNat_toNat'`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (Cell)

public section

theorem ofNat_toNat' (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lim0_ok {R : Nat × Nat × Nat → Prop} : ∀ q ∈ lim0, q = (0, 0, frameSize) ∨ R q :=
  fun _ hq => .inl (List.mem_singleton.mp hq)

variable {c : Call}

section
variable [Kraken.Labels]

/-- **The table's numbers are small**: its block does not wrap around. -/
theorem Tbl.small {g : Nat → BitVec 64} {d : MachineData} {i : Nat} {t : RawTable Nat Cell} {σ' : RtState}
    (h : Tbl c g d i t σ') : 40 * (t.mask + 1) ≤ (g 34).toNat ∧ (g 34).toNat + t.mask + 17 ≤ 2 ^ 64 ∧
      t.growth ≤ t.mask ∧ t.items ≤ t.mask := by
  obtain ⟨h1, h2, -⟩ := blk_bounds (h.rt.handed _ (List.mem_singleton_self _)).2.1
  have h3 := h.rep.growth
  have h4 := HashTable.RawTable.capOf_lt t.mask
  exact ⟨h1, h2, by omega, by omega⟩

theorem Tbl.noWrap {g : Nat → BitVec 64} {d : MachineData} {i : Nat} {t : RawTable Nat Cell} {σ' : RtState}
    (h : Tbl c g d i t σ') : NoWrap (cellTableBlock (g 34) t.mask).1 (cellTableBlock (g 34) t.mask).2 :=
  (h.rt.handed _ (List.mem_singleton_self _)).2.1

end

variable [Host] {k : Nat}

/-- **An edge into a cut whose windows lie in the function's blocks.** -/
theorem blkEdge (he : Entry c) {A B : Cut2} {mA mB : List (Nat × Nat)}
    (hrsA : A.rs = baseRs ++ mA) (hrsB : B.rs = baseRs ++ mB)
    (hroB : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) (hborn : ∀ r, 7 ≤ r → r < 7 + mB.length → r ∈ B.born)
    (hdA : ∀ q ∈ A.dirty, q = (0, 0, frameSize)) (hdB : B.dirty = [(0, 0, frameSize)])
    {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) A P g st)
    (hbA : BaseG c g) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 7 S lim = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1)
    (hl : ∀ q ∈ lim, q = (0, 0, frameSize) ∨ ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i))
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl st'.data)
    (hwin : ∀ p ∈ mB, 0 < p.2 ∧ ∃ q ∈ bl, Within (gOf σ (A.envAt k g st.data) p.1) p.2 q)
    (hpair : (∀ r, 7 ≤ r → r < 7 + mB.length → r ∈ B.ro) ∨ mB.length ≤ 1 ∨ ∃ a b, mB = [a, b] ∧
      Apart (gOf σ (A.envAt k g st.data) a.1) a.2 (gOf σ (A.envAt k g st.data) b.1) b.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, q ∈ baseBounds ∨
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  set g' := gOf σ (A.envAt k g st.data) with hg'
  have hbB : BaseG c g' := hbA.gOf hσ rfl
  have hget : ∀ r, 7 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      r < 7 + mB.length ∧ ∃ p, mB[r - 7]? = some p ∧ b = g' p.1 ∧ n = p.2 := fun r hr b n hb => by
    rw [regions_tail hrsB hbB hr, List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨p, hp, hq⟩ := hb
    have := (List.getElem?_eq_some_iff.mp hp).1
    cases hq
    exact ⟨by omega, p, hp, rfl, rfl⟩
  refine At2.step7 he hrsA hrsB hroB hdA hdB hA hbA hm hpc hok hσ hl (fun r hr b n hb => ?_)
    (fun r r2 hr hr2 hne b n b2 n2 hb hb2 hro => ?_) hal hbd hP
  · obtain ⟨hlt, p, hp, rfl, rfl⟩ := hget r hr b n hb
    obtain ⟨hpos, q, hq, hw⟩ := hwin p (List.mem_of_getElem? hp)
    have hin := hrt.within hq hw
    have hnw := (hrt.handed q hq).2.1
    refine ⟨fun i hi => (hin i hi).2.2, ?_, hpos, .inr ⟨fun i hi => (hin i hi).1, hborn r hr hlt⟩⟩
    unfold NoWrap Within at *
    omega
  · obtain ⟨hlt, p, hp, rfl, rfl⟩ := hget r hr b n hb
    obtain ⟨hlt2, p2, hp2, rfl, rfl⟩ := hget r2 hr2 b2 n2 hb2
    rcases hpair with h | h | ⟨a, b, rfl, h⟩
    · exact absurd (h r2 hr2 hlt2) (hro.resolve_left (not_not.mpr (h r hr hlt)))
    · omega
    · simp only [List.length_cons, List.length_nil] at hlt hlt2
      rcases (show r = 7 ∧ r2 = 8 ∨ r = 8 ∧ r2 = 7 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hp; cases hp2; exact h
      · cases hp; cases hp2; exact h.symm

end

end ProverX64V3Clmul.Execute.SegRun.Args
