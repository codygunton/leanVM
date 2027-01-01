module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepNFEnd
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.FWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Malloc

/-!
# A level of the climb: a full parent's split, its new node

From `Clk pi 11`: `malloc(464)` (`FM`), the new node `N` (`FB`, region `13`, ghost `96`). `QF`: the
level's context (`Ctx`), the parent `P` (ghost `89`, eleven entries), its bytes and `N`'s as maps
of `P`'s at the level's start (`XMap`); the middle entry's `Vec` and the right half the level's
(`c91`, `c92`, `c95`), `N` at `c96` among the function's blocks (`newBlk`).

- `qf_stack`: `QF` across a change on the stack.
- `clk_fm`: `Clk pi 11` to `FM`; `fm_fb`: `FM` to `FB`, or `handle_alloc_error`.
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

/-- The map with no claim. -/
def noF (_ : Nat) : Option Src := none

theorem XMap.noF {g : Nat → BitVec 64} {d0 d : DataMem} {a b : BitVec 64} : XMap g d0 d a b noF :=
  fun _ _ _ h => by cases h

/-- The middle entry's ghosts (`97` capacity, `98` buffer, `99` length, `100` key): `P`'s entry
`m`, once read. -/
def MidG (mid : Option Nat) (P : FNode) (g : Nat → BitVec 64) : Prop :=
  ∀ m, mid = some m → ∃ e, P.vals[m]? = some e ∧ (g 97).toNat = e.2.1 ∧ (g 98).toNat = e.2.2.1 ∧
    (g 99).toNat = e.2.2.2 ∧ (g 100).toNat = e.1

/-- The split's heights: the split below at `h` (ghost `90`), the root at `H` (`70`), `P` at
`h + 1`. -/
def EH (h H : Nat) (_ : List FNode) (P : FNode) (g : Nat → BitVec 64) : Prop :=
  (g 90).toNat = h ∧ (g 70).toNat = H ∧ P.h = h + 1

section
variable [Host] (rt : Runtime) (r : Run)

/-- **A full parent's split in progress**: the context in `d0`, the parent `P` (`89`) of eleven
entries, one above the right half; the other nodes' bytes as in `d0`; `P`'s and `N`'s (at `c96`)
as `fP` and `fN` say of `P`'s in `d0`; the facts `E`. -/
def QF (cj w : Nat) (c91 c92 c95 c96 : BitVec 64) (fP fN : Nat → Option Src) (mid : Option Nat)
    (E : List FNode → FNode → (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ ns nR nT v d0 P, Ctx rt r cj w (vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464) 0 (· = c95)
      ns nR nT v d0 g d ∧
    g 91 = c91 ∧ g 92 = c92 ∧ g 95 = c95 ∧ g 96 = c96 ∧
    P ∈ ns ∧ P.a = g 89 ∧ P.vals.length = 11 ∧ 0 < P.h ∧ nR.h + 1 = P.h ∧
    (∀ m ∈ ns, m.a ≠ P.a → AgreeBlks [(m.a, m.size)] d0 d.dmem) ∧
    XMap g d0 d.dmem P.a P.a fP ∧ XMap g d0 d.dmem P.a c96 fN ∧ MidG mid P g ∧ E ns P (gLow g)

end

section
variable [Host] {rt : Runtime} {r : Run}

theorem QF.ghosts {cj w : Nat} {c91 c92 c95 c96 : BitVec 64} {fP fN : Nat → Option Src}
    {mid : Option Nat} {E : List FNode → FNode → (Nat → BitVec 64) → Prop} {g g' : Nat → BitVec 64}
    {d : MachineData} (hg : ∀ j ≤ 100, g' j = g j) (h : QF rt r cj w c91 c92 c95 c96 fP fN mid E g d) :
    QF rt r cj w c91 c92 c95 c96 fP fN mid E g' d := by
  obtain ⟨ns, nR, nT, v, d0, P, hc, e91, e92, e95, e96, rest⟩ := h
  obtain ⟨hP, hPa, h1, h2, h3, h4, hmP, hmN, hM, hE⟩ := rest
  have hlow : gLow g' = gLow g := funext fun j => by
    unfold gLow; split
    · rename_i hj; exact hg j (by omega)
    · rfl
  exact ⟨ns, nR, nT, v, d0, P, hc.ghosts fun j hj => hg j (by omega),
    by rw [hg 91 (by omega)]; exact e91, by rw [hg 92 (by omega)]; exact e92,
    by rw [hg 95 (by omega)]; exact e95, by rw [hg 96 (by omega)]; exact e96, hP,
    by rw [hg 89 (by omega)]; exact hPa, h1, h2, h3, h4,
    hmP.ghosts fun j hj => hg j (by omega), hmN.ghosts fun j hj => hg j (by omega),
    fun m hm => by
      obtain ⟨e, he, h97, h98, h99, h100⟩ := hM m hm
      exact ⟨e, he, by rw [hg 97 (by omega)]; exact h97, by rw [hg 98 (by omega)]; exact h98,
        by rw [hg 99 (by omega)]; exact h99, by rw [hg 100 (by omega)]; exact h100⟩,
    by rw [hlow]; exact hE⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`PBase` across a change on the stack**, the function's blocks agreeing. -/
theorem pbase_stack (hr : r.Ok rt S) {cj w : Nat} {ns : List FNode} {ex : List HeapBlock}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : PBase rt r cj w ns ex g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hR : ∀ a, R a → scratchRet r.m0 S a) :
    PBase rt r cj w ns ex g d' ∧ AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex))
      d.dmem d'.dmem := by
  obtain ⟨hb, rest⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hag := Coll.RtIn.agree hr.2 hrt hs hR
  exact ⟨⟨Coll.blkG_congr hb hag (Coll.RtIn.stack hr.2 hrt hs hk hdf hR), rest⟩, hag⟩

/-- **`QF` across a change on the stack** (`N`'s map claiming nothing, or `N` a block). -/
theorem qf_stack (hr : r.Ok rt S) {cj w : Nat} {c91 c92 c95 c96 : BitVec 64}
    {fP fN : Nat → Option Src} {mid : Option Nat} {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : QF rt r cj w c91 c92 c95 c96 fP fN mid E g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hR : ∀ a, R a → scratchRet r.m0 S a) (hN : c96 ≠ 0 ∨ fN = noF) :
    QF rt r cj w c91 c92 c95 c96 fP fN mid E g d' := by
  obtain ⟨ns, nR, nT, v, d0, P, hc, e91, e92, e95, e96, hP, hPa, h1, h2, h3, hag, hmP, hmN, hM, hE⟩ :=
    h
  obtain ⟨hpb, hagB⟩ := pbase_stack hr hc.base hs hk hdf hR
  have hin : ∀ y ∈ flatBlocks ns ++ (vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464),
      y ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++
          (flatBlocks ns ++ (vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464)) :=
    fun y hy => List.mem_cons_of_mem _ (List.mem_append_right _ hy)
  have hnode : ∀ m ∈ ns, ∀ t < m.size, d'.dmem.get? (m.a + BitVec.ofNat 64 t) =
      d.dmem.get? (m.a + BitVec.ofNat 64 t) := fun m hm t ht =>
    hagB _ (hin _ (List.mem_append_left _ (node_mem_flat hm))) t ht
  have hPs : P.size = 464 := size_int h2
  refine ⟨ns, nR, nT, v, d0, P, hc.withBase hpb, e91, e92, e95, e96, hP, hPa, h1, h2, h3,
    fun m hm hmP b hb t ht => ?_, hmP.keep fun t ht => hnode P hP t (by omega), ?_, hM, hE⟩
  · rw [List.mem_singleton] at hb
    subst hb
    rw [hnode m hm t ht]
    exact hag m hm hmP _ (List.mem_singleton_self _) t ht
  · rcases hN with hN | rfl
    · have hx : ((c96, 464) : HeapBlock) ∈ vecBlock 2 c91.toNat c92.toNat ++ newBlk c96 464 :=
        List.mem_append_right _ (by simp only [newBlk, hN, ↓reduceIte, List.mem_singleton])
      exact hmN.keep fun t ht => hagB _ (hin _ (List.mem_append_right _ hx)) t ht
    · exact XMap.noF

omit [Host] in
/-- The ghosts after a call whose `σ` sets none up to `96`, the result past them. -/
theorem gC_low [Host] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env}
    {d2 : MachineData} (hσ : ∀ q ∈ σ, 96 < q.1) (hres : ∀ q ∈ res, 96 ≤ q.2) {j : Nat} (hj : j < 96) :
    gC σ res [] env d2 j = env.vars j := by
  have h1 : res.find? (fun q => q.2 == j) = none := by
    rw [List.find?_eq_none]
    intro q hq
    have := hres q hq
    simp only [beq_iff_eq]
    omega
  have h2 : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, v⟩ := q
      have ha := hσ (a, v) List.mem_cons_self
      simp only [List.lookup_cons]
      rw [show (j == a) = false from by simp only at ha; simp; omega]
      exact ih fun q hq => hσ q (List.mem_cons_of_mem _ hq)
  simp only [gC, h1, List.find?_nil, sv, h2, Option.getD_none, Sym.eval]

/-- **`Clk pi 11` to `FM`**: `malloc(464)` for the split's new node. -/
theorem clk_fm (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmal : MallocSpec rt Sc) {cj w h H pi : Nat} (hok : okF pi = true) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (Clk pi 11) (PK rt r cj w h H pi 11) g st) :
    Eventually (step1 Host.exe) (r.In S (FM pi) fun g' d ↦
      QF rt r cj w (g 91) (g 92) (g 95) (g' 96) idF noF none (EH h H) g' d ∧ (g' 96 = 0 → Host.refuses)) st := by
  simp only [okF, Bool.and_eq_true] at hok
  obtain ⟨l0, l1, hw, hP⟩ := m2_spec hok.1.1.1.1.1.1.1.1.1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hstop⟩, hret⟩, hrdi⟩, hrsp⟩, hww⟩, hok2⟩, hcov⟩ := hP
  have hlv : LeavesOf [l0, l1] l1 := .inr ⟨l0, _, _, _, rfl, hd, @c330_dead⟩
  obtain ⟨ns, nL, nR, nT, v, P, hcx, hL, hLa, hLh, -, -, -, hRh, hP, hPa, hPn, -, hPh, -, hh, hH⟩ :=
    hA.p
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  refine walk_one hr.1 hA hw hlv (by
    rw [hstop]; show (Host.addrOf (r.k + (Clk pi 11).ret)).toBitVec = _; rw [hret])
    fun st1 ⟨hm, _, hpc⟩ => ?_
  rw [hstop] at hpc
  have hreg : ∀ q b m, 11 ≤ q → ((Clk pi 11).regions g)[q]? = some (b, m) →
      ∃ y ∈ ns, y.a = b ∧ m ≤ y.size :=
    reg_nodes (l := [(88, 368), (89, 464), (95, 368)]) rfl fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨nL, hL, hLa, nL.size_ge⟩
      · exact ⟨P, hP, hPa, by rw [size_int (by omega)]⟩
      · exact ⟨nR, hcx.hR, hcx.hRa, nR.size_ge⟩
  have hext : ∀ q b m, 11 ≤ q → ((Clk pi 11).regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions (flatBlocks ns ++ vecBlock 2 (g 91).toNat (g 92).toNat) (b + BitVec.ofNat 64 i) := by
    intro q b m hq hbq i hi
    obtain ⟨y, hy, rfl, hym⟩ := hreg q b m hq hbq
    exact ⟨(y.a, y.size), List.mem_append_left _ (node_mem_flat hy),
      held_in hrt (y := (y.a, y.size)) (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (node_mem_flat hy)))) (by simp only; omega)⟩
  refine Eventually.bind (malloc_call (A := Clk pi 11) (B := FM pi) (σc := σside pi) (j := 96)
    (p := 13) (n := 464) hr hS hSc hmal hA hb rfl rfl hext hm hpc (by decide) (by decide) hrdi hrsp
    hww hok2 hcov (by simp [FM, mk, baseRs, pR]) rfl rfl fun d2 hb2 hag hrf => ⟨?_, hrf⟩)
    fun st2 hA2 => .done _ ⟨_, hA2⟩
  let g' := gC (σside pi) [(.rax, 96)] [] ((Clk pi 11).envAt r.k g st.data) d2
  have hg : ∀ j < 96, g' j = g j := fun j hj =>
    gC_low (fun q hq => by unfold σside at hq; split at hq <;> simp_all)
      (fun q hq => by simp at hq; subst hq; exact le_rfl) hj
  refine ⟨ns, nR, nT, v, d2.dmem, P, ?_, hg 91 (by omega), hg 92 (by omega), hg 95 (by omega), rfl,
    hP, by show P.a = g' 89; rw [hg 89 (by omega)]; exact hPa, hPn, by omega, by omega,
    fun _ _ _ _ _ _ _ => rfl, XMap.refl g' P.a, XMap.noF, (fun _ h => by cases h), ?_⟩
  rotate_left
  · refine ⟨?_, ?_, by omega⟩
    · rw [gLow_lt (by decide)]; exact (congrArg BitVec.toNat (hg 90 (by omega))).trans hh
    · rw [gLow_lt (by decide)]; exact (congrArg BitVec.toNat (hg 70 (by omega))).trans hH
  refine Ctx.ghosts (g := g) hg ⟨⟨?_, hcx.base.2⟩, hcx.links, hcx.ent,
    fun m hm => (hcx.at0 m hm).congr (hag.mono fun b hb' => ?_), hcx.hT, hcx.hTa, hcx.hTv, hcx.hTh,
    hcx.hR, hcx.hRa, hcx.hRp, hcx.hR69, hcx.mid⟩
  · simpa only [List.append_assoc] using hb2
  · rw [List.mem_singleton] at hb'
    subst hb'
    exact List.mem_append_left _ (node_mem_flat hm)

/-- **`FM` to `FB`**: a null result calls `handle_alloc_error`; else the block is `FB`'s region
`13`. -/
theorem fm_fb (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w pi : Nat} (hok : okF pi = true)
    {c91 c92 c95 : BitVec 64} {E : List FNode → FNode → (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (FM pi) (fun g' d ↦ QF rt r cj w c91 c92 c95 (g' 96) idF noF none E g' d ∧ (g' 96 = 0 → Host.refuses))
      g st) :
    Eventually (step1 Host.exe) (fun st' ↦ PnStop st' ∨ r.In S (FB pi) (fun g' d ↦ g' 96 ≠ 0 ∧
      QF rt r cj w c91 c92 c95 (g' 96) idF noF none E g' d) st') st := by
  simp only [okF, Bool.and_eq_true] at hok
  obtain ⟨l0, l1, hw, hP⟩ := m2_spec hok.1.1.1.1.1.1.1.1.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
  obtain ⟨⟨⟨⟨hs0, hc0⟩, hrsp0⟩, hl1⟩, hc1⟩ := hP
  have hal := atLeaf_sound hl1
  refine At2.walk hr.1 hA hw ⟨by show Stop.RetOk _ _ l0.stop; rw [hs0]; trivial,
    by show Stop.RetOk _ _ l1.stop; rw [hal.stop]; trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `malloc` failed: `handle_alloc_error(8, 464)`
    have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 96) (g 96)) (BitVec.ofNat 64 0) = true := allOf_mem hc _ hc0
    rw [Chunk.and64, Chunk.eq64] at hz
    rw [hs0] at hpc
    exact (ProverAsm.Runtime.X64.StopSite.stop_call_alloc hr.1 wSS rfl hpc
      (ProverAsm.Runtime.X64.StopSite.leaf_site hA (b := g 17) (n := fsz + 8) rfl (by decide) hm hrsp0) (hA.p.2 (by simpa using hz))).mono fun _ h => .inl (.of_alloc h)
  · rw [hal.stop] at hpc
    have hc96 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 96) (g 96)) (BitVec.ofNat 64 0) =
        false := allOf_mem hc _ hc1
    rw [Chunk.and64, Chunk.eq64] at hc96
    have h96 : g 96 ≠ 0 := fun h => by rw [h] at hc96; exact absurd hc96 (by decide)
    obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA rfl hm (.inr rfl) (writesWithin_of_edgeOk2 hal.ok)
    have hQ := qf_stack hr hA.p.1 hs hk hdf (fun _ h => h) (.inr rfl)
    obtain ⟨ns, nR, nT, v, d0, P, hcx, -, -, -, e96, hP, hPa, -, hPh, -⟩ := hA.p.1
    have hrt := hcx.base.1.2.2.2.2.2.2.2.2.2.2.2
    have hrt0 := hrt
    obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt0
    set nb := (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        (flatBlocks ns ++ (vecBlock 2 c91.toNat c92.toNat ++ newBlk (g 96) 464)) with hnb
    have hnew : newBlk (g 96) 464 = [(g 96, 464)] := by simp only [newBlk, h96, ↓reduceIte]
    have hxN : ((g 96, 464) : HeapBlock) ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (by rw [hnew]; exact List.mem_singleton_self _))))
    have hflat : ∀ y ∈ flatBlocks ns, y ∈ nb := fun y hy =>
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
    have hndF : ∀ y ∈ flatBlocks ns, y ≠ (g 96, 464) := by
      intro y hy he
      have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
      exact (List.nodup_append.mp h2).2.2 y hy _ (List.mem_append_right _ (by
        rw [hnew]; exact List.mem_singleton_self _)) he
    have hcovd : ∀ q ∈ (FM pi).dirty, covered [] [] (FM pi) (FB pi) q = true := by
      intro q hq
      have := List.all_eq_true.mp hal.cov q (List.mem_append_left _ hq)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      refine this.resolve_right ?_
      simp only [FM, mk, dirty0, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp
    refine .done _ (.inr ⟨_, hA.next (B := FB pi) hm hpc (σ := []) (p := 13) (lim := []) hal.ok ?_
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
        (List.all_eq_true.mpr hcovd) (by rwa [List.append_nil] at h))) .inr)
      ⟨h96, hQ⟩⟩)
    refine fresh_in hr.2 hS hA (by simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq]; exact ⟨take_rs rfl, rfl⟩)
      (B := FB pi) (p := 13) (by omega) rfl (by simp [FB, mk])
      (base_regions (take_rs rfl) (take_rs rfl) fun _ _ => rfl) hrt hxN (o := 0) (n := 464)
      (by simp) (by decide)
      (by show some (g 96, 464) = some (g 96 + BitVec.ofNat 64 0, 464); rw [BitVec.add_zero])
      (fun q b m hq hq13 hb => ?_) hk
    have hq' : q = 11 ∨ q = 12 := by omega
    rcases hq' with rfl | rfl
    · have : ((FB pi).regions g)[11]? = some (g 89, 464) := rfl
      rw [this, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(P.a, P.size), hflat _ (node_mem_flat hP), hndF _ (node_mem_flat hP), 0,
        by simp only; rw [size_int hPh], by rw [BitVec.add_zero, hPa]⟩
    · have : ((FB pi).regions g)[12]? = some (g 95, 368) := rfl
      rw [this, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(nR.a, nR.size), hflat _ (node_mem_flat hcx.hR), hndF _ (node_mem_flat hcx.hR), 0,
        by simp only; have := nR.size_ge; omega, by rw [BitVec.add_zero, hcx.hRa]⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
