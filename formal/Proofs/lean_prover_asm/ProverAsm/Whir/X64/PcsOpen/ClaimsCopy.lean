module

public import ProverAsm.Whir.X64.PcsOpen.Claims
public import Bridge.ProverAsm.Statement.Layout
import all ProverAsm.Whir.X64.PcsOpen.Edges
import ProverAsm.Contract.Commit.MerklePre

/-!
# `pcs::open`: the copy of the claims

The loop copies the caller's claims into the new block, 56 bytes each, and each point that is not empty into a block of its own. `Copied` is what the heap holds after some of them.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-! ## What the block of the claims holds -/

/-- The caller's claims. -/
def given (a : PcsOpenArgs) : List StackPoint := a.rest.map (pointOf a.μ)

theorem given_length (a : PcsOpenArgs) : (given a).length = a.rest.length := List.length_map _

/-- The seven words of a claim whose point is at `p`. Its `Vec` has the point's length as its capacity. -/
def claimWords (p : BitVec 64) (c : StackPoint) : List Nat := [c.lowPoint.length, p.toNat, c.lowPoint.length, c.offset] ++ ProverAsm.Statement.limbWords c.value

/-- The bytes of a point. -/
def ptBytes (c : StackPoint) : List UInt8 := c.lowPoint.flatMap E.toBytes

/-- The blocks of the copied points: none for an empty point. -/
def ptBlocks (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × Nat) := (ps.filter fun p ↦ 0 < p.2.lowPoint.length).map fun p ↦ (p.1, 24 * p.2.lowPoint.length)

/-- Their content. -/
def ptText (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × List UInt8) := (ps.filter fun p ↦ 0 < p.2.lowPoint.length).map fun p ↦ (p.1, ptBytes p.2)

/-- The copied claims in the block at `b`. -/
def slotText (b : BitVec 64) (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × List UInt8) := ps.mapIdx fun i p ↦ (off b (56 * i), wordsLE (claimWords p.1 p.2))

theorem ptBlocks_append (ps : List (BitVec 64 × StackPoint)) (p : BitVec 64 × StackPoint) : ptBlocks (ps ++ [p]) = ptBlocks ps ++ if 0 < p.2.lowPoint.length then [(p.1, 24 * p.2.lowPoint.length)] else [] := by
  unfold ptBlocks; by_cases h : 0 < p.2.lowPoint.length <;> simp [h]

theorem ptText_append (ps : List (BitVec 64 × StackPoint)) (p : BitVec 64 × StackPoint) : ptText (ps ++ [p]) = ptText ps ++ if 0 < p.2.lowPoint.length then [(p.1, ptBytes p.2)] else [] := by
  unfold ptText; by_cases h : 0 < p.2.lowPoint.length <;> simp [h]

theorem slotText_append (b : BitVec 64) (ps : List (BitVec 64 × StackPoint)) (p : BitVec 64 × StackPoint) :
    slotText b (ps ++ [p]) = slotText b ps ++ [(off b (56 * ps.length), wordsLE (claimWords p.1 p.2))] := by
  simp [slotText, List.mapIdx_append]

theorem ptBytes_length (c : StackPoint) : (ptBytes c).length = 24 * c.lowPoint.length := by
  unfold ptBytes
  induction c.lowPoint with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, show x.toBytes.length = 24 from rfl, List.length_cons]; omega

theorem claimWords_length (p : BitVec 64) (c : StackPoint) : (claimWords p c).length = 7 := rfl

/-- **The first `ps.length` claims are copied**: `ps` has each with the address of its point. -/
structure Copied [Kraken.Labels] (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (c : Nat) (ps : List (BitVec 64 × StackPoint)) : Prop where
  lad : Ladr a g c
  ood : OodG a m0 g
  count : g 46 = BitVec.ofNat 64 (a.rest.length + 1)
  al : (g 45).toNat % 8 = 0
  done : ps.map (·.2) = (given a).take ps.length
  le : ps.length ≤ a.rest.length
  ptrs : ∀ p ∈ ps, p.1 ≠ 0 ∧ p.1.toNat % 8 = 0 ∧ (p.2.lowPoint.length = 0 → p.1 = 8)

/-- The blocks and the content then. -/
def copyBlocks (a : PcsOpenArgs) (g : Nat → BitVec 64) (c : Nat) (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × Nat) := (g 45, 56 * (a.rest.length + 1)) :: (ptBlocks ps ++ ladBlocks g c)
def copyText (a : PcsOpenArgs) (g : Nat → BitVec 64) (ps : List (BitVec 64 × StackPoint)) : List (BitVec 64 × List UInt8) := slotText (g 45) ps ++ (ptText ps ++ ladText a g)

/-- The facts at 198: claim `i` is next. -/
def Q198 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps, Copied a m0 g c ps ∧ ps.length = i ∧ ps.length < a.rest.length ∧ g 51 = BitVec.ofNat 64 (56 * ps.length + 32) ∧ g 52 = BitVec.ofNat 64 ps.length ∧
    g 53 = off a.claims (56 * ps.length) ∧ g 54 = off (g 45) (56 * ps.length) ∧ HeapAt rt S σ0 m0 [] (copyBlocks a g c ps) (copyText a g ps) d

/-- The facts at 221: all claims are copied. -/
def Q221 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps, Copied a m0 g c ps ∧ ps.length = a.rest.length ∧ HeapAt rt S σ0 m0 [] (copyBlocks a g c ps) (copyText a g ps) d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k Sg : Nat} {Stp : MachineState → Prop}

/-- **A leaf that writes the frame alone keeps the heap and its content.** -/
theorem heap_frame (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st) (hcA : cutOk A = true)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [dF] = true) {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} (hH : HeapAt rt S σ0 m0 [] new txt st.data) :
    HeapAt rt S σ0 m0 [] new txt st1.data := by
  have hl : ∀ q ∈ [dF], RangeOk A g ([] : List (BitVec 64 × Nat)) q := fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact .inl ⟨rs_low (cutOk_spec hcA).1 (by decide), by decide⟩
  have hl' : ∀ q ∈ [dF], RangeOk A g new q := fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact .inl ⟨rs_low (cutOk_spec hcA).1 (by decide), by decide⟩
  refine heap_leaf hE hS (fun _ h => no_old h) hA hm hw hl' hH fun t ht => .inl ⟨ht, fun i hi hq => ?_⟩
  obtain ⟨⟨τ, h⟩, -⟩ := hH
  obtain ⟨b, hb, hin⟩ := (h.txt t ht).1
  exact h.st_off (stOk hE fun _ h => no_old h) hb (hin.byte hi) ((range_ok hE hS hA.fixed hl hq).resolve_right fun ⟨_, h, _⟩ => List.not_mem_nil h)

/-- **The regions of claim `i` in the loop's cuts**: the caller's claim, which the code reads, and its copy in the block at `b`. -/
theorem fresh_claim (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k A P g st) (hcA : cutOk A = true)
    (hg : ∀ j < 21, g' j = g j) (hB : B.rs = loopRs) (hcB : cutOk B = true) (hborn : B.born = [7] ∧ B.ro = [1, 2, 3, 4, 5, 6]) {i : Nat} {b : BitVec 64} (h53 : g' 53 = off a.claims (56 * i))
    (h54 : g' 54 = off b (56 * i)) (hi : i < a.rest.length) {d : MachineData} {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} (hH : HeapAt rt S σ0 m0 [] new txt d)
    (hx : (b, 56 * (a.rest.length + 1)) ∈ new) : Fresh2 m0 d (Out a m0) B g' 6 := by
  have r6 : (B.regions g')[6]? = some (off a.claims (56 * i), 56) := by rw [Cut.regions_get, hB]; show some (g' 53, 56) = _; rw [h53]
  have r7 : (B.regions g')[7]? = some (off b (56 * i), 56) := by rw [Cut.regions_get, hB]; show some (g' 54, 56) = _; rw [h54]
  have hcl : (a.claims, stackClaimBytes * a.rest.length) ∈ [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by simp
  obtain ⟨f1, f2, f3⟩ := read_facts hE hcl
  have hmap := read_mapped hE hcl
  have off_add : ∀ (x : BitVec 64) (j : Nat), off x (56 * i) + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (56 * i + j) := fun x j => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hin : ∀ j < 56, InRange a.claims (stackClaimBytes * a.rest.length) (off a.claims (56 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [off_add]; exact inRange_lt (by show _ < 56 * _; omega)
  have hmine : ∀ j < 56, InRegions (mineRs a m0) (off a.claims (56 * i) + BitVec.ofNat 64 j) := fun j hj => ⟨(a.claims, stackClaimBytes * a.rest.length), by simp [mineRs], hin j hj⟩
  obtain ⟨⟨τ, h⟩, -, -⟩ := id hH
  obtain ⟨bm, bw, -, -, -, -⟩ := h.rtAt.2.1.2.2 _ (h.mem_live hx)
  have sub : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → 56 * i + 56 ≤ n → (off x (56 * i)).toNat = x.toNat + 56 * i ∧ NoWrap (off x (56 * i)) 56 := fun {x n} hw hl => by
    unfold NoWrap at hw ⊢
    have : (off x (56 * i)).toNat = x.toNat + 56 * i := by rw [off]; exact toNat_add_ofNat _ _ (by omega)
    exact ⟨this, by omega⟩
  have s7 := sub bw (by omega)
  have s6 := sub f1.1 (by show _ ≤ 56 * _; omega)
  have hF7 : Fresh2 m0 d (Out a m0) B g' 7 := fresh_last (by rw [hB]; rfl) (by rw [hborn.1]; simp) r7 (by decide) (fun j hj => by rw [off_add]; exact bm _ (by show _ < 56 * _; omega)) s7.2
    (fun j hj => by rw [off_add]; exact base_out hE hS (fun _ h => no_old h) (h.base _ hx _ (inRange_lt (by show _ < 56 * _; omega)))) fun r hr b2 n2 hb2 => by
      rcases Nat.lt_or_ge r 6 with hr6 | hr6
      · obtain ⟨h1, -, h3⟩ := low_mine hA hcA hcB hg hr6 hb2
        exact .inl ⟨h1, h3⟩
      · obtain rfl : r = 6 := by omega
        rw [r6] at hb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact .inl ⟨by decide, hmine⟩
  intro r hr b2 n2 hb2
  rcases Nat.eq_or_lt_of_le hr with rfl | hr
  swap
  · exact hF7 r hr b2 n2 hb2
  rw [r6] at hb2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
  refine ⟨fun j hj => ?_, s6.2, fun r2 b3 n3 hne hb3 hro => ?_, fun _ j hj hO => hO (hmine j hj), fun hb => by rw [hborn.1] at hb; simp at hb⟩
  · rw [h.mem ?_ ?_, off_add]
    · exact hmap _ (by show _ < 56 * _; omega)
    · rintro (h1 | h1 | ⟨_, h1, _⟩)
      · rw [off_add] at h1; exact f2 _ (by show _ < 56 * _; omega) h1
      · rw [off_add] at h1
        have h2 := hmap (56 * i + j) (by show _ < 56 * _; omega)
        rw [Option.isNone_iff_eq_none.mp h1] at h2; cases h2
      · cases h1
    · exact Fragment.not_scratchRet_of_offStack hE.rtPre.1 f1 (hin j hj)
  · have hlt := regions_lt hb3
    rw [hB] at hlt
    have hlt : r2 < 8 := hlt
    have hr2 : r2 = 0 ∨ r2 = 7 := by
      rw [hborn.2] at hro
      have : r2 ∉ [1, 2, 3, 4, 5, 6] := hro.resolve_left (by simp)
      simp at this; omega
    rcases hr2 with rfl | rfl
    · have h17 : (B.regions g')[0]? = some (g 17, 344) := by rw [Cut.regions_get, hB]; show some (g' 17, 344) = _; rw [hg 17 (by decide)]
      rw [h17] at hb3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb3)
      have := frame_apart hE hS f1
      rw [base17 hA.fixed]
      unfold Apart at this ⊢
      have h1 := s6.1
      have h2 : 56 * i + 56 ≤ stackClaimBytes * a.rest.length := by show _ ≤ 56 * _; omega
      dsimp only at this h1
      omega
    · rw [r7] at hb3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb3)
      have := (hF7 7 (Nat.le_refl 7) _ _ r7).2.2.1 6 _ _ (by decide) r6 (.inl (by rw [hborn.2]; simp))
      unfold Apart at this ⊢
      omega

/-- **From 169**: to the loop, or past it, or the stop of the refused block. -/
theorem from_c169 (hp : NativeRustcX64.Placed code k) (hSg : 336 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) (hStp : Names m0 k Stp) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c169 (Q169 k rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ((∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 0) g st) ∨ ∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st := by
  obtain ⟨c, hL, hO, h46, hH⟩ := hA.p
  have hg8 : g 8 = BitVec.ofNat 64 a.rest.length := by
    rw [show g 8 = _ from hA.fixed.regs .r8, ← hE.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hg2 : g 2 = a.claims := (hA.fixed.regs .rcx).trans hE.rcx
  refine ProverAsm.Runtime.At2.walkReach hp hA w169 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ hr => ?_, fun st1 ⟨hm, hcd, hpc⟩ _ => ?_, fun st1 ⟨hm, hcd, hpc⟩ _ => ?_, trivial⟩
  · obtain ⟨-, hN, -⟩ | ⟨h0, -⟩ := hH
    · exact hStp.stop (by decide) hA.pc hN hr (stop_leaf hp hE hSg hA (by decide +kernel) hm hpc e371 w371 (.inr ⟨rfl, rfl⟩))
    · exact absurd ((test_zero hcd.1).mp rfl) h0
  all_goals
    obtain ⟨hz, -⟩ | ⟨-, hal, hH⟩ := hH
    · exact absurd ((test_zero hcd.2.1).mpr hz) (by decide)
    have hH1 : HeapAt rt S σ0 m0 [] (copyBlocks a g c []) (copyText a g []) st1.data := by
      exact heap_frame hE hSg hA (by decide +kernel) hm (by decide +kernel) hH
    have hC : Copied a m0 g c [] := ⟨hL, hO, h46, hal, rfl, Nat.zero_le _, fun _ h => by cases h⟩
  · have h00 : a.rest.length = 0 := by
      have h := (test_zero hcd.1).mp rfl
      change g 8 = 0 at h
      rw [hg8] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    exact .done _ (.inl (.inr ⟨_, next (P' := Q221 rt S σ0 a m0) (B := c221) (σ := []) hE hSg hA hm hpc e221a (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨c, [], hC, h00.symm, hH1⟩⟩))
  · have h00 : 0 < a.rest.length := by
      refine Nat.pos_of_ne_zero fun h => ?_
      have := (test_zero hcd.1).mpr (show g 8 = 0 by rw [hg8, h]; rfl)
      exact absurd this (by decide)
    refine .done _ (.inl (.inl ⟨_, next (P' := Q198 rt S σ0 a m0 0) (B := c198) (σ := σ198a) hE hSg hA hm hpc e198a (by decide +kernel) ?_ ?_
      ⟨c, [], ⟨⟨hL.mu, hL.arr, hL.cnt, hL.al, hL.len, hL.size, hL.caps⟩, hO, h46, hal, rfl, Nat.zero_le _, fun _ h => by cases h⟩, rfl, h00, rfl, rfl, ?_, ?_, hH1⟩⟩))
    · exact fresh_claim (i := 0) hE hSg hA (by decide +kernel) (fun j hj => gOf_low (by decide) hj) rfl (by decide +kernel) ⟨rfl, rfl⟩ (by show g 2 = _; rw [hg2]; exact (BitVec.add_zero _).symm) (b := g 45)
        (by exact (BitVec.add_zero _).symm) h00 hH1 List.mem_cons_self
    · intro q hq
      simp only [c198, loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    · show g 2 = _
      rw [hg2]; exact (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm

end
end
end ProverAsm.Whir.X64.PcsOpen
