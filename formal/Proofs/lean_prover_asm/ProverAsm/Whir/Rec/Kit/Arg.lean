module

public import ProverAsm.Whir.Rec.Kit.Entry
public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The call's arguments at a cut, and walks that read one more region

- `arg_keep`: the bytes of the call's arguments, but for the `ProverState`, are the entry's.
- `queries_word`: a level's number of queries in the configuration.
- `frame2_wf`: a template whose regions are the frame and one more object, off the stack and the stack argument, has a well formed environment. `slot_base`: a code offset in region `0`.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open LeanVM.Parameters

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m : MachineData} {q : BitVec 64}
  {f : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The arguments stay**: a mapped byte of an argument's region, but for the `ProverState`'s. -/
theorem arg_keep (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) {r : BitVec 64 × Nat} (hr : r ∈ a.regions.tail)
    (hm : (m0.dmem.get? q).isSome) (hq : InRange r.1 r.2 q) : m.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨hrt, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, hsh⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, hscr, ⟨-, -, -, hshared, -, -⟩⟩ := hE.pre
  have hr' : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
    rw [List.append_assoc]
    exact List.mem_append_left _ (List.mem_of_mem_tail hr)
  have hin : InRegions (a.regions ++ a.owned ++ a.psBufs.blocks) q := ⟨r, hr', hq⟩
  refine hk.quiet hm ?_ (Fragment.not_scratchRet_of_offStack hrt.1 (hreg.1 r hr').1 hq) (fun h ↦ hscr q h (inRegions_append.mpr (.inl hin)))
    (fun h ↦ (hshared q (.inl (.inl h))).2.2.2 (inRegions_append.mpr (.inr hin))) (fun hT h ↦ ?_) (fun e ↦ ?_) fun ⟨b, hb, hq'⟩ ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact (hreg.1 r hr').2.1 i hi
  · exact (hshared q (.inr (h.elim (fun h ↦ .inr ⟨hT, h⟩) fun ⟨i, _, hi, h⟩ ↦ .inl ⟨i, hi, .inr h⟩))).2.2.2 (inRegions_append.mpr (.inr hin))
  · refine (hsh q (.inr (.inr (by rw [e]; simp [InRange])))).1 ?_
    exact inRegions_append.mpr (.inr (inRegions_append.mpr (.inl hin)))
  · have hw := (hreg.1 b (region_of hb)).1.1
    rcases List.mem_cons.mp hb with rfl | hb
    · have hl : ((a.ps, 288) :: (a.regions.tail ++ (a.owned ++ a.psBufs.blocks))).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
        have := hreg.2
        rwa [List.append_assoc] at this
      exact not_both_of_apart ((List.pairwise_cons.mp hl).1 r (List.mem_append_left _ hr)) hw (hreg.1 r hr').1.1 hq' hq
    · have hl := hreg.2
      rw [List.append_assoc] at hl
      exact not_both_of_apart ((List.pairwise_append.mp hl).2.2 r (List.mem_of_mem_tail hr) b hb) (hreg.1 r hr').1.1 hw hq hq'

/-- **The number of queries of level `i`** in the configuration's buffer, off the stack and the stack argument. -/
theorem queries_word (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) {i : Nat} {level : Whir.Level}
    (hl : a.levels[i]? = some level) : WordAt m.dmem (off a.configBufs.queries (8 * i)) 8 level.queries ∧ NoWrap (off a.configBufs.queries (8 * i)) 8 ∧
      ∀ q, InRange (off a.configBufs.queries (8 * i)) 8 q → ¬ scratchRet m0 S q ∧ ¬ InRange (off (rspOf m0) 8) 8 q := by
  obtain ⟨hrt, -, -, -, -, -, hcfg, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -⟩ := hE.pre
  obtain ⟨-, -, -, -, -, -, hw, hu⟩ := hcfg
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hl
  have hi' : i < (a.levels.map (·.queries)).length := by rwa [List.length_map]
  have hu := hu i hi'
  rw [List.getElem_map, he] at hu
  have hr : (a.configBufs.queries, 8 * a.levels.length) ∈ a.regions.tail := by simp [RecArgs.regions, ConfigBufs.regions]
  have hr' : (a.configBufs.queries, 8 * a.levels.length) ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
    rw [List.append_assoc]
    exact List.mem_append_left _ (List.mem_of_mem_tail hr)
  rw [List.length_map] at hw
  unfold NoWrap at hw
  have e : (off a.configBufs.queries (8 * i)).toNat = a.configBufs.queries.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ {q}, InRange (off a.configBufs.queries (8 * i)) 8 q → InRange a.configBufs.queries (8 * a.levels.length) q := fun {q} hq ↦ by
    have hq := (inRange_iff (by omega)).mp hq
    exact (inRange_iff (by omega)).mpr (by omega)
  have hv := ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  refine ⟨hv.of_agree fun j hj ↦ arg_keep hE hk hr (hv.1 j hj) (hin (inRange_lt' hj)), by unfold NoWrap; omega, fun q hq ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · exact Fragment.not_scratchRet_of_offStack hrt.1 (hreg.1 _ hr').1 (hin hq)
  · refine (hE.arg.2.2 q h).2.1 (inRegions_append.mpr (.inl (inRegions_append.mpr (.inl (inRegions_append.mpr (.inr ⟨_, List.mem_of_mem_tail hr, hin hq⟩))))))

end

/-! ## A walk with one more region -/

theorem slot_base (m0 : MachineData) (F o i : Nat) : rspOf m0 - BitVec.ofNat 64 (F + 8) + BitVec.ofNat 64 (o + 8 + i) = slot m0 F o + BitVec.ofNat 64 i := by
  unfold slot
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F = x
  generalize BitVec.ofNat 64 o = y
  generalize rspOf m0 = z
  generalize BitVec.ofNat 64 i = u
  generalize BitVec.ofNat 64 8 = w
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_nf
  simp [← BitVec.sub_eq_add_neg]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f F n : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}

/-- **The environment of a template with the frame and one more region** is well formed. -/
theorem frame2_wf (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own st.data)
    (hS : F + 8 ≤ S) (hF : F % 16 = 8) {b : BitVec 64} (hA : A.regions g = [(rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + 8), (b, n)]) (h0 : 0 < n) (hm : Mapped st.data.dmem b n) (hw : NoWrap b n)
    (hoff : ∀ q, InRange b n q → ¬ scratchRet m0 S q ∧ ¬ InRange (off (rspOf m0) 8) 8 q) : (A.envAt k g st.data).WFRo := by
  let A0 : Cut2 := { i := 0, rs := [(17, F + 16 + 8)], regs := [], words := [] }
  have hwf := frame_wf (k := k) (A := A0) (g := fun _ ↦ rspOf m0 - BitVec.ofNat 64 (F + 8)) H hAr h hS ⟨rfl, rfl, hF, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, fun _ hw ↦ absurd hw List.not_mem_nil⟩ rfl
  have hb : (A0.envAt k (fun _ ↦ rspOf m0 - BitVec.ofNat 64 (F + 8)) st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + 8) := rfl
  have hw0 := hwf.noWrap 0 _ _ hb
  have h1 := H.rsp
  have h2 := hAr.wrap
  have h3 := H.sub hS
  refine wf_of (fun r hr ↦ ?_) ?_
  · rw [hA] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hwf.mapped 0 _ _ hb, hw0⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨hm, hw⟩
  · rw [hA]
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    refine Fragment.apart_of_disjoint (by omega) h0 hw0 hw fun q hq hq' ↦ ?_
    obtain ⟨h4, h5⟩ := hoff q hq'
    have hq := (inRange_iff hw0).mp hq
    rw [h3] at hq
    by_cases h6 : q.toNat < (rspOf m0).toNat + 8
    · exact h4 (H.stkR.mpr (by omega))
    · have e : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      exact h5 ((inRange_iff (by omega)).mpr (by omega))

end

end

end ProverAsm.Whir.Rec.Kit
