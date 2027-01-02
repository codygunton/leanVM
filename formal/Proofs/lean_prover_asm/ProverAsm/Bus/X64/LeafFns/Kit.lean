module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Vec
public import ProverAsm.Bus.X64.LayoutOf.Fn.Contract
public import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# Rules for a function's cuts, beside those of `LayoutOf/Fn`

- `AtO.ali`: places known as an offset of a region, at a cut;
- `AtO.learnLd`: a region's words known as their own loads;
- `AtO.stay`: a leaf that writes nothing, to a cut with no open range: what the blocks held, they hold;
- `wrote`: a word that a leaf wrote.
-/

namespace ProverAsm.Bus.X64.LeafFns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks inRegions_nil)

@[expose] public section

/-- Words of a region, each its own load. -/
def ldW (r : Nat) (os : List Nat) : List Write := os.map fun o ↦ ⟨r, o, 8, .load r o 8⟩

/-- Words that a leaf wrote. -/
def wr (S : SState) (r : Nat) (vs : List (Nat × Sym)) : Bool :=
  vs.all fun q ↦ (List.range 8).all fun t ↦ decide (findWrite r (q.1 + t) S.mem = some (q.2, t))

end

public section

variable [Host] {z : Pm} {k nb : Nat} {wr' : List Nat} {σ : RtState} {A B : Cut2}
  {bl bl' : (Nat → BitVec 64) → List Blk} {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState} {σs : List (Nat × Sym)}

/-- **Places known at a cut.** -/
theorem AtO.ali (hA : AtO z k nb wr' A bl P g st) (al : List (Sym × Nat × Int))
    (h : ∀ q ∈ al, q.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtO z k nb wr' { A with aliases := al } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with aliases := fun x r o hl ↦ h (x, r, o) (mem_of_lookup hl) },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **A region's words**, each its own load. -/
theorem AtO.learnLd (hA : AtO z k nb wr' A bl P g st) {r n : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n))
    {os : List Nat} (hos : ∀ o ∈ os, o + 8 ≤ n) : AtO z k nb wr' { A with words := A.words ++ ldW r os } bl P g st :=
  AtO.learn hA _ fun w hw ↦ by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw
    refine ⟨rfl, usizeAt_load fun i hi ↦ ?_⟩
    have hbs : (A.envAt k g st.data).base r = b := Env.base_eq hb
    rw [hbs, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    have := hos o ho
    exact hA.wf.mapped r b n hb _ (by omega)

/-- A leaf that writes nothing keeps memory. -/
theorem no_write (hwf : (A.envAt k g st.data).WFRo) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [] = true) (a : BitVec 64) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hwf hw a fun ⟨_, h, _⟩ ↦ nomatch h

/-- **A leaf that writes nothing**, to a cut with no open range. -/
theorem AtO.stay (C : z.Ok) {A0 : Cut2} {g0 : Nat → BitVec 64} {P0 : (Nat → BitVec 64) → DataMem → Prop}
    (hA0 : AtO z k nb wr' A0 bl P0 g0 st)
    (hA : AtO z k nb wr' A bl' P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σs A B nb Sy [] = true)
    (hck : edgeCk z.F nb wr' A B σs nb [] = true) (hb0 : bl' g = bl g0)
    (hbB : blks nb B (gOf σs (A.envAt k g st.data)) = [])
    (hP : ∀ d, P0 g0 d → P' (gOf σs (A.envAt k g st.data)) d) :
    AtO z k nb wr' B (fun _ ↦ bl g0) P' (gOf σs (A.envAt k g st.data)) st' := by
  refine AtO.edge C hA hm hpc hok hck fun σ' H ↦ ?_
  rw [hbB, hb0] at *
  have hw : writesWithin Sy [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hs := no_write (st' := st') hA.wf hm hw
  obtain ⟨-, σ1, H0⟩ := hA0.p
  refine H.move .rfl opIn_nil fun d hd ↦ hP d (H0.box d fun a ha _ ↦ ?_)
  rw [hd a ha inRegions_nil, hs]

omit [Host] in
/-- **A word that a leaf wrote.** -/
theorem wrote [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r n : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, n)) {vs : List (Nat × Sym)} (h : wr S r vs = true) {o : Nat} {v : Sym}
    (hv : (o, v) ∈ vs) (ho : o + 8 ≤ n) : UsizeAt m.dmem (off b o) (v.eval env).toNat := by
  refine ProverAsm.Bus.X64.LayoutTables.usizeAt_of_bytes fun i hi ↦ ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h _ hv)
  exact ProverAsm.Bus.X64.LayoutTables.word_at hm hb ho (fun t ht ↦ by simpa using h1 t (List.mem_range.mpr ht)) i hi

end

#guard_axioms AtO.ali
#guard_axioms AtO.learnLd
#guard_axioms AtO.stay
#guard_axioms wrote

end ProverAsm.Bus.X64.LeafFns
