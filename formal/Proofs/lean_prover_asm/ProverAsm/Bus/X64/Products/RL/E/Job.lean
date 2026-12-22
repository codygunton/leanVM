module

public import ProverAsm.Bus.X64.Products.RL.E.Cuts
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Kit

/-!
# `gkr::prove_products_with`: `RL`'s part e's dispatch sites, the job's words

The words part e's cuts hold for its three dispatch sites, from the local area's base `l`:
- `vertical::fold`'s closure (`folds2_0`), called on this thread at 7779 (`sl`) with its environment
  at 1344 (`w1344`);
- the job, published at 8040 and drained on this thread at 8129 (`drain_into_slots`): its data at
  1680, the slots' view at 672, the closures at 2448, the environment at 2128 (`wEnv`), its view
  `jobY` (`SlotJobSpec`'s `SlotView`: slots of 384 bytes, an `Option<[[F192; 4]; 3]>` each).

`envW_ptrs`: the environment's seven pointers (`VFoldEnvAt`'s); `jobY_words`: the view's words
(`SlotView.Inv`'s first part).
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open R BIN RL

@[expose] public section

/-- The environment's seven words' targets in the local area: the jobs, the `SplitEq`, the halves,
the runs, the trees, the challenge, the groups (`wEnv`, `w1344`). -/
def envOffs : List Nat := [648, 1728, 1416, 992, 1216, 1472, 2312]

/-- The environment's words at `o`. -/
def envW (o : Nat) : List Write := (envOffs.zipIdx).map fun (t, j) => ⟨8, o + 8 * j, 8, .ptr 8 t⟩

theorem envW_2128 : envW 2128 = wEnv := by decide
theorem envW_1344 : envW 1344 = w1344 := by decide

/-- Part e's job's view, the local area at `l`: the job's data at 1680, the slots' view at 672, the
closures at 2448, the environment at 2128; `T` slots of 384 bytes at `slots`, each 12 `F192`s. -/
def jobY (l slots : BitVec 64) (T : Nat) : SlotView where
  data := off l 1680
  v := off l 672
  rc := off l 2448
  env := off l 2128
  slots := slots
  T := T
  stride := 384
  k := 12

/-- The job's words in part e's cuts: the view (the slots, `1`, the count), the job, the closures. -/
def wJob : List Write :=
  [⟨8, 672, 8, v 1407⟩, ⟨8, 680, 8, .lit 1⟩, ⟨8, 688, 8, v 1403⟩, ⟨8, 1680, 8, .ptr 8 672⟩,
    ⟨8, 1688, 8, .ptr 8 2448⟩, ⟨8, 2448, 8, .ptr 8 2128⟩]

theorem wJob_wQ : ∀ w ∈ wJob, w ∈ wQ := by decide

theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A word a cut holds**, as a `usize` at the cut's state. -/
theorem cut_usizeAt (hA : At2 k m0 fsz Out H c P g st) {r o : Nat} {s : Sym} (hw : (⟨r, o, 8, s⟩ : Write) ∈ c.words) :
    UsizeAt st.data.dmem (off ((c.envAt k g st.data).base r) o) (s.eval (c.envAt k g st.data)).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hA.m.known _ hw i hi

/-- **A word a cut holds**, as a `WordAt` at the cut's state. -/
theorem cut_wordAt (hA : At2 k m0 fsz Out H c P g st) {r o : Nat} {s : Sym} (hw : (⟨r, o, 8, s⟩ : Write) ∈ c.words) :
    WordAt st.data.dmem (off ((c.envAt k g st.data).base r) o) 8 (s.eval (c.envAt k g st.data)).toNat :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt (cut_usizeAt hA hw)

/-- **The environment's pointers** at `o` in a cut that holds `envW o`: word `j` the local area's
`envOffs[j]`. -/
theorem envW_ptrs (hA : At2 k m0 fsz Out H c P g st) {o : Nat} (hw : ∀ w ∈ envW o, w ∈ c.words) :
    ∀ j (h : j < 7), PtrAt st.data.dmem (off (off ((c.envAt k g st.data).base 8) o) (8 * j))
      (off ((c.envAt k g st.data).base 8) (envOffs[j]'(by simpa [envOffs] using h))) := by
  intro j hj
  have hj' : j < envOffs.length := by simpa [envOffs] using hj
  have hm : (⟨8, o + 8 * j, 8, .ptr 8 envOffs[j]⟩ : Write) ∈ envW o :=
    List.mem_map.mpr ⟨(envOffs[j], j), List.mem_iff_getElem?.mpr
      ⟨j, by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem hj']⟩, rfl⟩
  have := cut_usizeAt hA (hw _ hm)
  rw [off_off]
  have e : Sym.eval (c.envAt k g st.data) (.ptr 8 envOffs[j]) = off ((c.envAt k g st.data).base 8) envOffs[j] := by
    simp [Sym.eval, off, BitVec.ofInt_natCast]
  rw [e] at this
  exact this

/-- **The job's view's words** in a cut that holds `wJob`: `SlotView.Inv`'s words, the slots at
ghost 1407, their count ghost 1403. -/
theorem jobY_words (hA : At2 k m0 fsz Out H c P g st) (hw : ∀ w ∈ wJob, w ∈ c.words) :
    ∀ w ∈ (jobY ((c.envAt k g st.data).base 8) (g 1407) (g 1403).toNat).words,
      WordAt st.data.dmem w.1 8 w.2 := by
  intro w hw'
  have kw : ∀ {r o : Nat} {s : Sym}, (⟨r, o, 8, s⟩ : Write) ∈ wJob →
      WordAt st.data.dmem (off ((c.envAt k g st.data).base r) o) 8 (s.eval (c.envAt k g st.data)).toNat :=
    fun h => cut_wordAt hA (hw _ h)
  simp only [SlotView.words, jobY, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [Sym.eval, BitVec.ofInt_ofNat, off] using kw (r := 8) (o := 1680) (s := .ptr 8 672) (by decide)
  · rw [off_off]
    simpa [Sym.eval, BitVec.ofInt_ofNat, off] using kw (r := 8) (o := 1688) (s := .ptr 8 2448) (by decide)
  · exact kw (r := 8) (o := 672) (s := v 1407) (by decide)
  · rw [off_off]
    simpa [Sym.eval] using kw (r := 8) (o := 680) (s := .lit 1) (by decide)
  · rw [off_off]
    exact kw (r := 8) (o := 688) (s := v 1403) (by decide)
  · simpa [Sym.eval, BitVec.ofInt_ofNat, off] using kw (r := 8) (o := 2448) (s := .ptr 8 2128) (by decide)

end

end

end ProverAsm.Bus.X64.Products.RL.E
