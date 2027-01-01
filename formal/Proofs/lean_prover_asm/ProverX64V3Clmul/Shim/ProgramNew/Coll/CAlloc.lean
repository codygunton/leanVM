module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CColl
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CFree

/-!
# `Program::new`'s collect: the `Vec`'s allocation

`pa_step`: `__rust_alloc(32 L, 8)`, to `al`. `al_step`: a null buffer ends at
`raw_vec::handle_error` (a stop entry); else the loop's head with nothing moved (`hd0`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero gOf_some gOf_none)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **From `pa`**: the `Vec`'s buffer allocated, or none. -/
theorem pa_step (hra : RustAllocSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {cj : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S pa (PPa rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S al (PAl rt r cj) g' st') st := by
  obtain ⟨t, h, D, ⟨hb, h2⟩, hsh, hag, h77, hc0, hcn, h82, h69, h70, h71, htag⟩ := hA.p
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hn64 : 32 * t.count < 2 ^ 64 := by omega
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wPa ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine alloc_call hra hSc hr hA (by decide +kernel) rfl hm hpc ww_pa rsp_pa
    (j := 82) (n := 32 * t.count) rdi_pa h82 (by omega) hn64 rsi_pa hrt rfl
    e_pa_al (by decide +kernel) rfl rfl rfl ?_
  intro d2 g' hg hcase
  have e : ∀ q, q ≠ 73 → g' q = g q := hg
  rcases hcase with h0 | ⟨hne0, hrt2, hkeep, hmap, hnw⟩
  · exact .inl h0
  refine .inr ⟨hne0, t, h, D, BTree.nodeBlocks progGeom t, ⟨⟨?_, ?_⟩, hsh, by rw [e 77 (by decide)]; exact h77,
    hcn, Nat.zero_le _, fun b => ?_, fun b hb' i hi => ?_, fun i hi => by simp at hi, hmap, hnw, ?_,
    by rw [← h70]; exact (g 70).isLt⟩, hc0,
    by rw [e 69 (by decide)]; exact h69, by rw [e 70 (by decide)]; exact h70,
    by rw [e 71 (by decide)]; exact h71, by unfold Tag; rw [e 79 (by decide)]; exact htag⟩
  · have hvb : vecBlock 32 t.count (g' 73).toNat = [(g' 73, 32 * t.count)] := by
      simp [vecBlock, show t.count ≠ 0 by omega]
    have hl : (g 31, 128 * r.prog.length) :: bytecodeBlocks st.data.dmem (nBlk r.prog.length)
        (g 65).toNat cj ++ (BTree.nodeBlocks progGeom t ++ t.entries.flatMap valBlock) ++
          [(g' 73, 32 * t.count)] = (g 31, 128 * r.prog.length) :: bytecodeBlocks st.data.dmem
        (nBlk r.prog.length) (g 65).toNat cj ++ collNb (BTree.nodeBlocks progGeom t) t t.count (g' 73) := by
      rw [collNb, hvb]; simp only [List.cons_append, List.append_assoc]
    have hb2 : BlkG rt r cj (collNb (BTree.nodeBlocks progGeom t) t t.count (g' 73)) g d2 :=
      blkG_congr3 hb (fun b hb' i hi => hkeep b (List.mem_append_left _ hb') i hi) (hl ▸ hrt2)
    exact (phaseG_ghosts (g := g) (fun j hj => e j (by revert j; decide)) ⟨hb2, h2⟩).1
  · exact (phaseG_ghosts (g := g) (fun j hj => e j (by revert j; decide)) ⟨hb, h2⟩).2
  · rw [ProverAsm.Bus.X64.BTree.restBlocks_zero]
    exact ⟨fun h => ⟨h, List.not_mem_nil⟩, fun h => h.1⟩
  · rw [hkeep b (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb'))) i hi]
    exact hag b hb' i hi
  · rw [ProverAsm.Bus.X64.BTree.restBlocks_zero]
    obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt
    exact ((List.nodup_append.mp hnd).2.1).sublist (List.sublist_append_left _ _)

/-- **From `al`**: a null buffer, `handle_error` with the alignment `8`; else the loop's head. -/
theorem al_step (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S al (PAl rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => PnStop st' ∨ ∃ g', r.At S hd0 (PHd0 rt r cj) g' st') st := by
  have h77z : ∀ t : PNode, 0 < t.count → t.count ≤ 2 ^ 14 → g 77 = BitVec.ofNat 64 t.count →
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 77) (.var 77)) (.lit 0)).eval
        (al.envAt r.k g st.data) = false := by
    intro t h0 h1 h77
    rw [c_zero]
    refine decide_eq_false fun he => ?_
    have : (g 77).toNat = t.count := by rw [h77, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact absurd (this.symm.trans he) (by omega)
  have hnull : g 73 ≠ 0 → ∃ t h D live, CS rt r cj t h D 0 [] live g st.data ∧ 0 < t.count ∧
      g 69 = t.addr ∧ (g 70).toNat = h ∧ g 71 = BitVec.ofNat 64 t.count ∧ Tag g := fun h0 =>
    (hA.p.resolve_left fun h => h0 h.1).2
  have hv73 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 73) (.var 73)) (.lit 0)).eval
      (al.envAt r.k g st.data) = decide ((g 73).toNat = 0) := c_zero
  have hne : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 73) (.var 73)) (.lit 0))).eval
      (al.envAt r.k g st.data) = b → b = true → g 73 ≠ 0 := by
    rintro b hb rfl h0
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.sb_not, hv73, h0] at hb
    simp at hb
  -- the empty map's leaves: the length is not `0`
  have dead : ∀ c77 c73 : Bool,
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 77) (.var 77)) (.lit 0)).eval
        (al.envAt r.k g st.data) = c77 → c77 = true →
      (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 73) (.var 73)) (.lit 0))).eval
        (al.envAt r.k g st.data) = c73 → c73 = true → False := by
    rintro c77 c73 h77 rfl h73 rfl
    obtain ⟨t, h, D, live, hcs, h0, -⟩ := hnull (hne _ h73 rfl)
    rw [h77z t h0 hcs.2.2.2.1 hcs.2.2.1] at h77
    cases h77
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wAl
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf] at hc
    exact (dead _ _ hc.2.1 rfl hc.2.2.1 rfl).elim
  · simp only [CondsOk, AllOf] at hc
    exact (dead _ _ hc.2.2.1 rfl hc.2.2.2.1 rfl).elim
  · simp only [CondsOk, AllOf] at hc
    exact (dead _ _ hc.2.2.2.2.1 rfl hc.2.2.2.2.2.1 rfl).elim
  · simp only [CondsOk, AllOf] at hc
    exact (dead _ _ hc.2.2.2.2.1 rfl hc.2.2.2.2.2.1 rfl).elim
  · simp only [CondsOk, AllOf] at hc
    exact (dead _ _ hc.2.2.2.1 rfl hc.2.2.2.2.1 rfl).elim
  · -- the loop's head
    simp only [CondsOk, AllOf] at hc
    obtain ⟨t, h, D, live, hcs, h0, h69, h70, h71, htag⟩ := hnull (hne _ hc.2.1 rfl)
    have e : ∀ j, j ≠ 78 → gOf [(78, .var 71)] (al.envAt r.k g st.data) j = g j := fun j hj =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hj])
    have hrt := hcs.1.1.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA rfl hm (.inl rfl) ww_al4
    refine .done _ (.inr ⟨_, next_c (B := hd0) (σ := [(78, .var 71)]) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_al_hd0 (keys_none (by decide)) (l1 := al.dirty ++ [(0, 0, fsz)])
      (l2 := []) (List.append_nil _).symm (by decide +kernel) rfl hrt (fresh_none11 rfl)
      (fun q hq hql => absurd hql (by have : hd0.rs.length = 11 := rfl; omega))
      (fun _ _ _ _ _ _ hq _ _ hb => (regions_none11 rfl hq hb).elim) (fun q hq => by cases hq)
      (fun q hq => by cases hq) ⟨t, h, D, live, cs_ghosts (fun j hj => e j (by revert j; decide))
        (cs_stack hr hcs hs hk hdf fun _ h => h), h0, by rw [e 69 (by decide)]; exact h69,
        by rw [e 70 (by decide)]; exact h70, by rw [gOf_some rfl]; exact h71,
        by unfold Tag; rw [e 79 (by decide)]; exact htag⟩⟩)
  · -- `handle_error`
    have h0 : g 73 = 0 := by
      simp only [CondsOk, AllOf, ProverAsm.Bus.X64.LayoutOf.DyingNext.sb_not, hv73] at hc
      exact BitVec.eq_of_toNat_eq (by simpa using hc)
    exact .done _ (.inl (.of_fail ⟨hpc.1, lit_ne hm rdi_al (by decide), hA.p.elim (·.2) fun h => absurd h0 h.1⟩))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
