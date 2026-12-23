module

public import ProverAsm.Bus.X64.Products.RL.E.Cuts
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.Drain

/-!
# `gkr::prove_products_with`: `RL`'s part e's dispatch sites, the job's words

The words part e's cuts hold for its three dispatch sites, from the local area's base `l`:
- `vertical::fold`'s closure (`folds2_0`), called on this thread at 7779 (`sl`) with its environment
  at 1344 (`w1344`);
- the job, published at 8040 and drained on this thread at 8129 (`drain_into_slots`): its data at
  1680, the slots' view at 672, the closures at 2448, the environment at 2128 (`wEnv`), its view
  `jobY` (`SlotJobSpec`'s `SlotView`: slots of 384 bytes, an `Option<[[F192; 4]; 3]>` each).

`envW_ptrs`: the environment's seven pointers (`VFoldEnvAt`'s); `jobY_words`: the view's words;
`jobY_inv`: `SlotView.Inv` from them and the slots' block's facts, the premise of the job's
`SlotJobSpec` (`VFoldJobSpec`) at 8040 and 8129. `slot_inline`: the dispatcher's own call of a
`SlotJobSpec` trampoline on one claim of every task (8129), as worker `w0` below the slots' count.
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

/-- A byte at `o` of the local area at `l`, its 3072 bytes not wrapping around. -/
theorem off_toNat {l : BitVec 64} (hl : NoWrap l 3072) {o : Nat} (ho : o < 3072) :
    (off l o).toNat = l.toNat + o := by
  unfold NoWrap at hl
  rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- **The job's view's invariant** (`SlotView.Inv`) from its words in the local area at `l`
(`jobY_words`), the slots mapped, not wrapping around and apart from the local area and the
`tls_index`, the `tls_index` in place. -/
theorem jobY_inv [Kraken.Labels] {l slots : BitVec 64} {T : Nat} {d : DataMem} (hl : NoWrap l 3072)
    (hw : ∀ w ∈ (jobY l slots T).words, WordAt d w.1 8 w.2)
    (hap : ∀ p, InRange l 3072 p → ¬(jobY l slots T).Slots p)
    (hmap : Mapped d slots (384 * T)) (hnw : slots.toNat + 384 * T < 2 ^ 64) (htls : TlsIndexAt d)
    (htap : ∀ i < 16, ¬(jobY l slots T).Slots (addrOf tlsIndex + BitVec.ofNat 64 i)) :
    (jobY l slots T).Inv d := by
  have hin : ∀ o i, o + i < 3072 → InRange l 3072 (off l o + BitVec.ofNat 64 i) := fun o i h => by
    rw [show off l o + BitVec.ofNat 64 i = off l (o + i) from off_off l o i,
      ProverX64V3Clmul.Runtime.inRange_iff hl, off_toNat hl h]
    omega
  have hw' : ∀ o, o + 8 ≤ 3072 → (off l o).toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, ¬(jobY l slots T).Slots (off l o + BitVec.ofNat 64 i) := fun o ho => by
    unfold NoWrap at hl
    exact ⟨by rw [off_toNat hl (by omega)]; omega, fun i hi => hap _ (hin o i (by omega))⟩
  refine ⟨fun w hw0 => ⟨hw w hw0, ?_⟩, hmap, hnw, (show 8 + 24 * 12 ≤ 384 by omega), htls, htap, ?_, ?_⟩
  · simp only [SlotView.words, jobY, List.mem_cons, List.not_mem_nil, or_false] at hw0
    rcases hw0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw' 1680 (by omega)
    · rw [off_off]; exact hw' 1688 (by omega)
    · exact hw' 672 (by omega)
    · rw [off_off]; exact hw' 680 (by omega)
    · rw [off_off]; exact hw' 688 (by omega)
    · exact hw' 2448 (by omega)
  · unfold NoWrap at hl ⊢; show (off l 1680).toNat + 16 ≤ _; rw [off_toNat hl (by omega)]; omega
  · unfold NoWrap at hl ⊢; show (off l 672).toNat + 24 ≤ _; rw [off_toNat hl (by omega)]; omega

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

/-- A `SlotJobSpec` job's invariant: the view's, the constants, the environment read from `inputs`,
the inputs and the outputs `W` apart from the slots, mapped. -/
def SlotInv [Kraken.Labels] (y : SlotView) (P : DataMem → Prop) (inputs W : BitVec 64 → Prop) (d : DataMem) : Prop :=
  y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧ (∀ p, inputs p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ W p) ∧
    (∀ p, W p → ¬ y.Slots p) ∧ ∀ p, inputs p ∨ W p → (d.get? p).isSome

/-- A `SlotJobSpec` job's bytes: the view's (`SlotView.J`), the constants, the inputs, the outputs. -/
def SlotJ [Kraken.Labels] (y : SlotView) (cell : BitVec 64) (inputs W : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  y.J cell p ∨ RodataBytes p ∨ inputs p ∨ W p

/-- **The dispatcher's own claim of a `SlotJobSpec` job** (trampoline `i`, `tasks` tasks): the
claim `⟨0, tasks, w0⟩` of every task by worker `w0` below the slots' count `y.T`, from the runtime at
`σ` and the scratches holding `lines`, the job's bytes and the stack off the runtime's state; no heap
of the job's own (`heapPre_nil`). It returns with the claim's effect (its tasks' outputs, its slot's
values, outside `RtFrame`) and the runtime gone to some `σ'` and `lines'` (`RtStep`), or stops. -/
theorem slot_inline [Host] {rt : Runtime} {S dtp : Nat} {cell : BitVec 64} {i : Fin 6} {y : SlotView}
    {vt : BitVec 64} {tasks : Nat} {P : DataMem → Prop} {inputs : BitVec 64 → Prop} {val : Nat → List LeanVM.Parameters.E}
    {out : Nat → DataMem → DataMem} {W : BitVec 64 → Prop}
    (hj : SlotJobSpec rt S dtp cell i y vt tasks P inputs val out W) (hpos : 0 < tasks) {w0 : Nat}
    (hw0 : w0 < y.T) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} :
    SpecOrStop (Kraken.label! (trampoline i))
      (fun m ↦ ClaimPre S ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ cell (SlotInv y P inputs W)
          (SlotJ y cell inputs W) (fun _ _ ↦ True) ⟨0, tasks, w0⟩ m ∧ ProverAsm.Runtime.RtAt rt σ m.dmem ∧
        TlsScratch σ y.T tbs dtp lines m.dmem ∧
        ∀ p, SlotJ y cell inputs W p ∨ scratchRet m S p → OffRt σ y.T tbs dtp lines p)
      (fun m m' ↦ ∃ σ' lines', ClaimPost S (fun c d ↦ y.slotEff val c (loopEff out c d)) Eq σ σ' y.T lines lines'
          ⟨0, tasks, w0⟩ m m' ∧ RtStep rt y.T tbs dtp σ lines σ' lines' m m') := by
  intro m hP
  refine (hj tbs ⟨0, tasks, w0⟩ ⟨hpos, le_rfl, hw0⟩ σ lines m
    ⟨hP.1, heapPre_nil, hP.2.1, hP.2.2.1, hP.2.2.2⟩).mono fun _ h => h.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', hc, hs, -⟩
  exact ⟨hpc, hsp, σ', lines', hc, hs⟩

end

end ProverAsm.Bus.X64.Products.RL.E
