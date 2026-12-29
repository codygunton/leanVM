module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CEnd
public import ProverAsm.Heavy

/-!
# `Program::new`'s collect (`CollectStep`)

`collect_step`: from `coll` the `Vec`'s allocation and the loop, or an empty map's end, then the
front's path freed (`zf0`), `zf0` as `zf` (the capacity's ghost `106` is the length's `77`), and its
leaf to `srt`. The loop terminates: each climb's step is one node up the path (`pre.length - j`),
each entry one fewer left (`count - k`).

Panic sites proved dead in the collect: `.LBB188_322` (`coll_step`), `.LBB188_346` (`hd0_step`,
`hd_step`), `.LBB188_333` (`cl_step`), `.LBB188_268` (`st_step`) and, behind it only, `.LBB188_336`
and `.LBB188_347` (the drop of the rest of the map after a `None` value, which `st_step` excludes).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.path BTree.Step)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_none)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

variable {rel : Option (BitVec 64 → Prop)}

/-! ## A cut's words restated -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz' : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut with other words**, each one of the cut's at the same place, of the same value. -/
theorem At2.words {c : Cut2} (hA : At2 k m0 fsz' Out H c P g st rel) (ws : List Write)
    (hw : ∀ w ∈ ws, ∃ w' ∈ c.words, w'.r = w.r ∧ w'.off = w.off ∧ w'.n = w.n ∧
      w'.v.eval (c.envAt k g st.data) = w.v.eval (c.envAt k g st.data)) :
    At2 k m0 fsz' Out H { c with words := ws } P g st rel := by
  refine ⟨hA.pc, hA.fixed, hA.wf, { hA.m with known := ?_ }, hA.kept, hA.frame, hA.outer, hA.born,
    hA.p⟩
  intro w hw' i hi
  obtain ⟨w', hw'm, hr, ho, hn, hv⟩ := hw w hw'
  have := hA.m.known w' hw'm i (by rw [hn]; exact hi)
  rw [hr, ho, hv] at this
  exact this

end

/-! ## The end's last steps -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat}

omit [Host] in
theorem zf_eq : zf = { zf0 with words := zf.words } := rfl

omit [Host] in
theorem zf_words : ∀ w ∈ zf.words, w ∈ zf0.words ∨ w = slotW 312 (.var 77) := by decide +kernel

omit [Host] in
theorem zf0_106 : slotW 312 (.var 106) ∈ zf0.words := by decide +kernel

omit [Host] in
theorem slotW_eq (o : Nat) (v : Sym) : (slotW o v).r = 0 ∧ (slotW o v).v = v := by
  simp [slotW]

/-- **`zf0` as `zf`**: the capacity's ghost `106` is the length's. -/
theorem zf_of {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S zf0 (PZf0 rt r cj) g st) :
    r.At S zf (PZf0 rt r cj) g st := by
  rw [zf_eq]
  refine At2.words hA zf.words fun w hw => ?_
  rcases zf_words w hw with h | rfl
  · exact ⟨w, h, rfl, rfl, rfl, rfl⟩
  · refine ⟨_, zf0_106, rfl, rfl, rfl, ?_⟩
    show (Sym.var 106).eval _ = (Sym.var 77).eval _
    simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.envAt_vars]
    exact hA.p.2

/-- **From `zf`, `srt`.** -/
theorem zf_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S zf (PZf0 rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => r.In S srt (PSrt rt r cj) st') st := by
  obtain ⟨⟨es, hv⟩, -⟩ := hA.p
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZf ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA rfl hm (.inl rfl) ww_zf
  refine .done _ ⟨_, next_c (B := srt) (σ := []) hr hS hA (by decide +kernel) (by decide +kernel) hm hpc
    e_zf_srt (keys_none (by decide)) (l1 := zf.dirty ++ [(0, 0, fsz)]) (l2 := [])
    (List.append_nil _).symm cov_zf_srt rfl hv.1.1.2.2.2.2.2.2.2.2.2.2.2 (fresh_none11 rfl)
    (fun q hq hql => absurd hql (by have : srt.rs.length = 11 := rfl; omega))
    (fun _ _ _ _ _ _ hq _ _ hb => (regions_none11 rfl hq hb).elim) (fun q hq => by cases hq) ?_
    ⟨es, vecG_ghosts (fun j _ => gOf_none rfl) (vecG_stack hr hv hs hk hdf fun _ h => h)⟩⟩
  intro q hq
  have hb : srt.bounds = [alignFactAt 0 (slot 256) 16] := rfl
  rw [hb, List.mem_singleton] at hq
  subst hq
  exact al_frame hr hS (base0_of hA (B := srt) rfl rfl) (by decide) (by decide)

/-- **From `zf0`, `srt`.** -/
theorem zf0_run (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S zf0 (PZf0 rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => r.In S srt (PSrt rt r cj) st') st :=
  zf_step hr hS (zf_of hA)

/-! ## The loop -/

variable {Sc : Nat}

/-- **The climb, to the entry.** -/
theorem cl_run (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {t : PNode} {hh : Nat}
    {D : DataMem} {k : Nat} {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step} :
    ∀ m j g st, pre.length - j = m → r.At S cl (PCl rt r cj t hh D k pre s post j) g st →
      Eventually (step1 Host.exe)
        (fun st' => ∃ g', r.At S Coll.st (PSt rt r cj t hh D k pre s post) g' st') st := by
  have hS : fsz ≤ S := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j g st hm hA
    have hj : j < pre.length := hA.p.choose_spec.2.2.2.1
    refine Eventually.bind (cl_step hr hS hA) fun st1 ⟨g1, hA1⟩ => ?_
    refine Eventually.bind (cc_step hfree hSc hr hA1) fun st2 hA2 => ?_
    refine Eventually.bind (ca_step hr hS hA2) fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3⟩ | ⟨g3, hA3⟩ | ⟨g3, hA3⟩
    · exact ih _ (by omega) (j + 1) g3 st3 rfl hA3
    · exact nx_run hr hS _ g3 st3 rfl hA3
    · exact nr_run hr hS _ g3 st3 rfl hA3

/-- **From the front's leaf, the entry's store**: the next head, or the path's end. -/
theorem entry_run (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {t : PNode}
    {hh : Nat} {D : DataMem} {k : Nat} {st : MachineState} (h : EntryAt rt S r cj t hh D k st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S hd (PHd rt r cj t hh D (k + 1)) g' st') ∨
      (∃ g', r.At S z (PZ rt r cj t hh D 0) g' st')) st := by
  have hS : fsz ≤ S := by omega
  have hst : ∀ {pre s post} g st, r.At S Coll.st (PSt rt r cj t hh D k pre s post) g st →
      Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S hd (PHd rt r cj t hh D (k + 1)) g' st') ∨
        (∃ g', r.At S z (PZ rt r cj t hh D 0) g' st')) st := fun g st hA =>
    Eventually.bind (st_step hr hS hA) fun st1 ⟨g1, hA1⟩ => st2_step hr hS hA1
  rcases h with ⟨g, pre, s, post, hA⟩ | ⟨g, pre, s, post, hA⟩
  · exact hst g st hA
  · exact Eventually.bind (cl_run hfree hSc hr _ 0 g st rfl hA) fun st1 ⟨g1, hA1⟩ => hst g1 st1 hA1

/-- **The loop from its head after `k` entries, to the path's end.** -/
theorem hd_run (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {t : PNode} {hh : Nat}
    {D : DataMem} : ∀ m k g st, t.count - k = m → r.At S hd (PHd rt r cj t hh D k) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S z (PZ rt r cj t hh D 0) g' st') st := by
  have hS : fsz ≤ S := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k g st hm hA
    have hk : k < t.count := hA.p.choose_spec.2.2.1
    refine Eventually.bind (hd_step hr hS hA) fun st1 h1 => ?_
    refine Eventually.bind (entry_run hfree hSc hr h1) fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | h
    · exact ih _ (by omega) (k + 1) g2 st2 rfl hA2
    · exact .done _ h

/-- **From the first leaf, to the path's end.** -/
theorem rt_run (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S Coll.rt (PRt rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st') st := by
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (rt_step hr hS hA) fun st1 ⟨t, hh, D, h1⟩ => ?_
  refine Eventually.bind (entry_run hfree hSc hr h1) fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2⟩ | ⟨g2, hA2⟩
  · exact Eventually.mono (hd_run hfree hSc hr _ 1 g2 st2 rfl hA2) fun _ ⟨g', h⟩ => ⟨g', t, hh, D, h⟩
  · exact .done _ ⟨g2, t, hh, D, hA2⟩

/-- **The collect** (`CollectStep`), `__rust_alloc` and `free` by their contracts. -/
theorem collect_step (hra : RustAllocSpec rt Sc) (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) :
    CollectStep rt S := by
  intro r hr cj g st hA
  have hS : fsz ≤ S := by omega
  have hz : ∀ st1, (∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st1) →
      Eventually (step1 Host.exe) (fun st' => AtAllocFailure st' ∨ r.In S srt (PSrt rt r cj) st') st1 :=
    fun st1 ⟨g1, t, hh, D, hA1⟩ => Eventually.mono (Eventually.bind (z_run hfree hSc hr hA1)
      fun st2 ⟨g2, hA2⟩ => zf0_run hr hS hA2) fun _ h => .inr h
  refine Eventually.bind (coll_step hr hS hA) fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | ⟨g1, hA1⟩ | h | ⟨g1, hA1⟩ | ⟨g1, hA1⟩
  · refine Eventually.bind (pa_step hra hSc hr hA1) fun st2 ⟨g2, hA2⟩ => ?_
    refine Eventually.bind (al_step hr hS hA2) fun st3 h3 => ?_
    rcases h3 with h | ⟨g3, hA3⟩
    · exact .done _ (.inl h)
    exact Eventually.bind (hd0_run hr hS hA3) fun st4 ⟨g4, hA4⟩ =>
      Eventually.bind (rt_run hfree hSc hr hA4) fun st5 h5 => hz st5 h5
  · exact Eventually.mono (zf0_run hr hS hA1) fun _ h => .inr h
  · exact hz st1 h
  · exact Eventually.bind (zx_run hr hS _ g1 st1 rfl hA1) fun st2 h2 => hz st2 h2
  · exact Eventually.bind (zd_run hr hS _ g1 st1 rfl hA1) fun st2 h2 => hz st2 h2

end

end

#guard_axioms collect_step

end ProverX64V3Clmul.Shim.ProgramNew.Coll
