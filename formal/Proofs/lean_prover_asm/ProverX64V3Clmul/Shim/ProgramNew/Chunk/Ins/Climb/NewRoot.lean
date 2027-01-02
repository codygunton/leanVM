module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.NRWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Links
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Kit
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Malloc
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Loop
public import ProverAsm.Heavy

/-!
# A new root (`NewRoot`)

From `NR` (the root split; its right half detached, the middle entry out of the nodes): `NC`, then
`malloc(464)` (`malloc_call`) returns to `NM`; a null result calls `handle_alloc_error`, a stop entry
(the allocation's failure, an environmental stop); else the block is `NB`'s region `13`, and the
code writes the new root: `parent` `0`, length `1`, the middle entry, the old root and the right
half its children (`nrCfg`), the old root's and the right half's `parent` and `parent_idx`, the
map's height and length one more; then the key's entry `PG`.

The panics on the way are dead: `.LBB188_344` (the height plus one is `0`) by `LinksX.height_lt`,
`.LBB188_345` (the split not at the root's height) by `PNR`'s `g 90 = g 70`.

- `PNRx ex`: `PNR`, the function holding the blocks `ex` besides; `PNM`, `PNB`: `NM`'s and `NB`'s.
- `nr_nc`, `nc_nm`, `nm_step`, `nb_step`, `new_root`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

section
variable [Host] (rt : Runtime) (r : Run)

/-- **`PNR`, the function holding `ex` besides.** -/
def PNRx (cj w : Nat) (ex : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns nL nR nT v, PBase rt r cj w ns (vecBlock 2 (g 91).toNat (g 92).toNat ++ ex) g d ∧
    LinksX ns (g 69) (g 70).toNat (g 95) ∧ entries ns = (g 71).toNat ∧
    (∀ m ∈ ns, m.At d.dmem) ∧
    nT ∈ ns ∧ nT.a = g 80 ∧ nT.vals[(g 79).toNat]? = some v ∧ nT.h = 0 ∧
    nL ∈ ns ∧ nL.a = g 69 ∧ nL.h = (g 90).toNat ∧ g 90 = g 70 ∧
    nR ∈ ns ∧ nR.a = g 95 ∧ nR.h = (g 90).toNat ∧ nR.p = 0 ∧ g 95 ≠ g 69 ∧ MidOk cj w g

/-- **`malloc` returned** (`NM`): a block `g 96`, unless `0`, held. -/
def PNM (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 96 ≠ 0 → PNRx rt r cj w [(g 96, 464)] g d) ∧ (g 96 = 0 → Host.refuses)

/-- **The new root's block** (`NB`): `g 96`, not `0`, held. -/
def PNB (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 96 ≠ 0 ∧ PNRx rt r cj w [(g 96, 464)] g d

end

section
variable [Host] {rt : Runtime} {r : Run}

theorem pnrx_of_pnr {cj w : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : PNR rt r cj w g d) : PNRx rt r cj w [] g d := by
  obtain ⟨ns, nL, nR, nT, v, hB, rest⟩ := h
  exact ⟨ns, nL, nR, nT, v, by rw [List.append_nil]; exact hB, rest⟩

/-- **`PNRx` reads the ghosts below `96`.** -/
theorem pnrx_ghosts {cj w : Nat} {ex : List HeapBlock} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j < 96, g' j = g j) (h : PNRx rt r cj w ex g d) : PNRx rt r cj w ex g' d := by
  obtain ⟨ns, nL, nR, nT, v, ⟨hb, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩, hl, he, hat, hT, hTa, hTv,
    hTh, hL, hLa, hLh, h9070, hR, hRa, hRh, hRp, h9569, hm1, hm2, hm3, hm4⟩ := h
  have e : ∀ j, j < 96 → g' j = g j := hg
  refine ⟨ns, nL, nR, nT, v, ⟨?_, hcj, ?_, ?_, hlo, hhi, ?_, ?_, hvo⟩, ?_, ?_, hat, hT, ?_, ?_, hTh,
    hL, ?_, ?_, ?_, hR, ?_, ?_, hRp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 91 (by omega), e 92 (by omega)]
    exact blkG_ghosts (fun j hj => e j (by
      simp only [blkGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj; omega)) hb
  · rw [e 67 (by omega)]; exact h67
  · rw [e 72 (by omega), e 31 (by omega)]; exact h72
  · rw [e 74 (by omega), e 31 (by omega)]; exact h74
  · rw [e 71 (by omega)]; exact h71
  · rw [e 69 (by omega), e 70 (by omega), e 95 (by omega)]; exact hl
  · rw [e 71 (by omega)]; exact he
  · rw [e 80 (by omega)]; exact hTa
  · rw [e 79 (by omega)]; exact hTv
  · rw [e 69 (by omega)]; exact hLa
  · rw [e 90 (by omega)]; exact hLh
  · rw [e 90 (by omega), e 70 (by omega)]; exact h9070
  · rw [e 95 (by omega)]; exact hRa
  · rw [e 90 (by omega)]; exact hRh
  · rw [e 95 (by omega), e 69 (by omega)]; exact h9569
  · rw [e 93 (by omega), e 91 (by omega)]; exact hm1
  · rw [e 91 (by omega)]; exact hm2
  · rw [e 93 (by omega)]; exact hm3
  · rw [e 91 (by omega)]; exact hm4

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`PNRx` across a write on the stack.** -/
theorem pnrx_stack (hr : r.Ok rt S) {cj w : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : PNRx rt r cj w ex g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : PNRx rt r cj w ex g d' := by
  obtain ⟨ns, nL, nR, nT, v, ⟨hb, hB⟩, hl, he, hat, rest⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hag := Coll.RtIn.agree hr.2 hrt hs hR
  refine ⟨ns, nL, nR, nT, v, ⟨Coll.blkG_congr hb hag (Coll.RtIn.stack hr.2 hrt hs hk hdf hR), hB⟩,
    hl, he, fun m hm => (hat m hm).congr (hag.mono fun b hb' => ?_), rest⟩
  rw [List.mem_singleton] at hb'
  subst hb'
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_left _ (node_mem_flat hm)))

/-- `PNRx` across a leaf that writes the frame alone. -/
theorem pnrx_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt r.k g st.data) Sy d') {lim : List (Nat × Nat × Nat)}
    (hlim : lim = [(0, 0, fsz)] ∨ lim = []) (hw : writesWithin Sy lim = true) {cj w : Nat}
    {ex : List HeapBlock} {g' : Nat → BitVec 64} (h : PNRx rt r cj w ex g' st.data) :
    PNRx rt r cj w ex g' d' := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hc0 hm hlim hw
  exact pnrx_stack hr h hs hk hdf fun _ h => h

/-- **`NR` to `NC`**: the middle entry's capacity stored on the frame. -/
theorem nr_nc (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S NR (PNR rt r cj w) g st) :
    Eventually (step1 Host.exe) (r.In S NC (PNRx rt r cj w [])) st := by
  refine At2.walk hr.1 hA (cuts := ccuts) (jt := jt) wNR ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine .done _ ⟨_, hA.next (B := NC) hm hpc (σ := []) (p := 13) (lim := [(0, 0, fsz)]) ok_NRC
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov_NRC h)) .inr)
    (pnrx_ghosts (g := g) (fun j _ => Coll.gOf_none rfl)
      (pnrx_leaf hr hS hA rfl hm (.inl rfl) ww_NR (pnrx_of_pnr hA.p)))⟩

/-- **`NC` to `NM`**: `malloc(464)`. -/
theorem nc_nm (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmal : MallocSpec rt Sc) {cj w : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S NC (PNRx rt r cj w []) g st) :
    Eventually (step1 Host.exe) (r.In S NM (PNM rt r cj w)) st := by
  obtain ⟨ns, nL, nR, nT, v, hB, hl, he, hat, hT, hTa, hTv, hTh, hL, hLa, hLh, h9070, hR, hRa, hRh,
    hRp, h9569, hmid⟩ := hA.p
  have hb := hB.1
  refine At2.walk hr.1 hA (cuts := ccuts) (jt := jt) wNC ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hlenNC : NC.rs.length = 13 := rfl
  -- the regions past the base ones: the old root and the right half, in their blocks
  have hext : ∀ q b m, 11 ≤ q → (NC.regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions (flatBlocks ns ++ (vecBlock 2 (g 91).toNat (g 92).toNat ++ []))
        (b + BitVec.ofNat 64 i) := by
    intro q b m hq hb' i hi
    have hq13 : q < 13 := hlenNC ▸ regions_lt (B := NC.toCut) hb'
    obtain ⟨x, hx, hxa, hxs⟩ : ∃ x ∈ ns, x.a = b ∧ m ≤ x.size := by
      have hsz := fun (y : FNode) => y.size_ge
      interval_cases q
      · refine ⟨nL, hL, ?_, ?_⟩
        · have : (NC.regions g)[11]? = some (g 69, 368) := rfl
          rw [this, Option.some.injEq, Prod.mk.injEq] at hb'
          rw [hLa, hb'.1]
        · have : (NC.regions g)[11]? = some (g 69, 368) := rfl
          rw [this, Option.some.injEq, Prod.mk.injEq] at hb'
          rw [← hb'.2]; exact hsz nL
      · refine ⟨nR, hR, ?_, ?_⟩
        · have : (NC.regions g)[12]? = some (g 95, 368) := rfl
          rw [this, Option.some.injEq, Prod.mk.injEq] at hb'
          rw [hRa, hb'.1]
        · have : (NC.regions g)[12]? = some (g 95, 368) := rfl
          rw [this, Option.some.injEq, Prod.mk.injEq] at hb'
          rw [← hb'.2]; exact hsz nR
    obtain ⟨-, σ, hrtσ, -, -, -, ⟨-, how⟩, -, -⟩ := hb.2.2.2.2.2.2.2.2.2.2.2
    have hxN : (x.a, x.size) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
          (flatBlocks ns ++ (vecBlock 2 (g 91).toNat (g 92).toNat ++ [])) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (node_mem_flat hx)))
    have hnw := (hrtσ.2.1.1.2.2 _ (how _ hxN).2.1).2.2.2.2.2
    refine ⟨(x.a, x.size), List.mem_append_left _ (node_mem_flat hx), ?_⟩
    rw [← hxa]
    exact ProverAsm.Bus.X64.BTree.inRange_off (by omega) (by simp only at hnw; omega)
  refine Eventually.bind (malloc_call (A := NC) (B := NM) (σc := []) (j := 96) (p := 13)
    (n := 464) (P' := PNM rt r cj w) hr hS hSc hmal hA hb rfl rfl hext hm hpc (by decide) (by decide)
    rdi_NC rsp_NC ww_NC ok_NCM cov_NCM (by decide) rfl rfl fun d2 hb2 hag hrf => ⟨?_, hrf⟩)
    fun st2 hA2 => .done _ ⟨_, hA2⟩
  intro h96
  let g' := gC [] [(.rax, 96)] [] (NC.envAt r.k g st.data) d2
  have hg : ∀ j < 96, g' j = g j := fun j hj => by
    simp only [g', gC, List.find?_cons, List.find?_nil]
    rw [show ((96 : Nat) == j) = false from by simp; omega]
    rfl
  have hnew : newBlk (g' 96) 464 = [(g' 96, 464)] := by
    unfold newBlk; exact ite_eq_right_of_eq_false _ _ (eq_false h96)
  refine pnrx_ghosts (g := g) hg ?_
  refine ⟨ns, nL, nR, nT, v, ⟨?_, hB.2⟩, hl, he, fun m hm => (hat m hm).congr (hag.mono
    fun b hb' => ?_), hT, hTa, hTv, hTh, hL, hLa, hLh, h9070, hR, hRa, hRh, hRp, h9569, hmid⟩
  · rw [hnew] at hb2
    simpa only [List.append_nil, List.append_assoc] using hb2
  · rw [List.mem_singleton] at hb'
    subst hb'
    exact List.mem_append_left _ (node_mem_flat hm)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
