module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public import ProverX64V3Clmul.KeccakGkr.Skip.XorEqK
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.XorEqK

/-!
# `run_group` in segments that carry only the words they read (x86-64)

Word `i < 4540` is the frame's word `i` for `i < 788`, else the block's word `i - 788`. A state `St` between two segments has registers, vector registers and what is
known of each word (`f i`; `none` for a word that is not known). `AtSt s V m`: the machine `m` is at `s`, with the variables `V`.

A segment is walked from the words that it reads (`St.narrow`), so the walk searches a short list. Its writes are in the ranges `wr` (`wCov`), and each word there is the next
state's up to the order of XORs (`xeqK`). `seg_ok`: then the machine goes from the one state to the next, if a word outside `wr` that the next state knows is known before.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-! ## States -/

/-- A state between two segments: registers, vector registers, and what is known of each word. -/
structure St where
  regs : List (Reg64 × Sym)
  vregs : List (RegMm × List Sym)
  f : Nat → Option Sym

/-- Word `i` of the frame and the block, with the value `v`. -/
def wAt (i : Nat) (v : Sym) : Write := if i < 788 then ⟨0, 8 * i, 8, v⟩ else ⟨1, 8 * (i - 788), 8, v⟩

/-- The jump tables' entries. -/
def jtWords : List Write :=
  (List.range 2).flatMap fun t ↦ (List.range 4).map fun j ↦ ⟨2 + t, 4 * j, 4, .un (.bytes 0 4) .W64 (.var (jtVar t j))⟩

/-- The known words among `is`. -/
def wordsOf (f : Nat → Option Sym) (is : List Nat) : List Write := is.filterMap fun i ↦ (f i).map (wAt i)

/-- The indices of the ranges `rs` (first index, number). -/
def idxs (rs : List (Nat × Nat)) : List Nat := rs.flatMap fun r ↦ (List.range r.2).map (r.1 + ·)

/-- An index is in one of the ranges. -/
def inRs (rs : List (Nat × Nat)) (i : Nat) : Bool := rs.any fun r ↦ decide (r.1 ≤ i) && decide (i < r.1 + r.2)

/-- The state's template, with every known word. -/
def St.cut (s : St) : CutT := ⟨s.regs, wordsOf s.f (List.range 4540) ++ jtWords, s.vregs⟩

/-- The state's template with the words of `need` only. -/
def St.narrow (s : St) (need : List (Nat × Nat)) : CutT := ⟨s.regs, wordsOf s.f (idxs need) ++ jtWords, s.vregs⟩

/-- **The machine `m` is at the state `s`**, whose values are closed. -/
def AtSt [Kraken.Labels] (s : St) (V : Nat → BitVec 64) (m : MachineData) : Prop :=
  AtCut lay s.cut V m ∧ ∀ i < 4540, ∀ v, s.f i = some v → closedB v = true

/-! ## The check of a segment -/

/-- The jumps of the prologue and the two passes, and their targets. -/
def jtRG : List (Nat × Nat) :=
  [(1338, 1366), (1364, 1583), (1369, 1455), (1412, 1476), (1433, 1476), (1454, 1476), (1480, 2354), (1707, 2272), (1735, 1336), (1760, 1771),
    (1769, 1929), (1774, 1848), (1792, 1806), (1811, 1882), (1829, 1882), (1847, 1882), (1884, 2263), (1986, 2257), (2006, 1758), (2011, 1742)]

/-- A walk ends as the step `stp` says, at directive `j`. -/
def stopB (stp : Step) (j : Nat) : Stop → Bool
  | .at j' => stp == .at && j' == j
  | .jmpAt t => match stp with
    | .jmp t' l j' => t == t' && j' == j && decide (SkipClmulSkipBlockClosure1.code[j]? = some (.label l))
    | .at => false
  | _ => false

/-- The first word of a write. -/
def wIdx (w : Write) : Nat := (if w.r = 0 then 0 else 788) + w.off / 8

/-- The words of a write are in the ranges `wr`. -/
def wCov (wr : List (Nat × Nat)) (w : Write) : Bool :=
  (List.range ((w.off % 8 + w.n + 7) / 8)).all fun t ↦ inRs wr (wIdx w + t)

/-- The leaf's word `i` is the next state's. -/
def valOk (S : SState) (f : Nat → Option Sym) (i : Nat) : Bool :=
  match f i with
  | none => true
  | some v => closedB v && xeqK 8 (loadSym (S.mem ++ S.known) (wAt i v).r (wAt i v).off 8) v

/-- **The segment from the state `s` at directive `i` to `s'` at `j`**, which reads known words of `need` only and writes in `wr` only. -/
def segOk (s : St) (i : Nat) (need wr : List (Nat × Nat)) (s' : St) (j : Nat) (stp : Step := .at) : Bool :=
  match run code jtRG (if stp == .at then [j] else []) i (lay.S (s.narrow need)) with
  | some [lf] => need.all (fun r ↦ decide (r.1 + r.2 ≤ 4540)) && (stopB stp j lf.stop && (edgeOk lay lf.S ⟨s'.regs, [], s'.vregs⟩ &&
      (leafOk lay lf.S && (lf.S.mem.all (wCov wr) && (idxs wr).all (valOk lf.S s'.f)))))
  | _ => false

end

public section

/-! ## A segment -/

theorem mem_wordsOf {f : Nat → Option Sym} {is : List Nat} {w : Write} (h : w ∈ wordsOf f is) : ∃ i ∈ is, ∃ v, f i = some v ∧ w = wAt i v := by
  obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, hi, v, hv, rfl⟩

theorem wordsOf_mem {f : Nat → Option Sym} {is : List Nat} {i : Nat} {v : Sym} (hi : i ∈ is) (h : f i = some v) : wAt i v ∈ wordsOf f is :=
  List.mem_filterMap.mpr ⟨i, hi, by rw [h]; rfl⟩

theorem mem_idxs {rs : List (Nat × Nat)} {i : Nat} : i ∈ idxs rs ↔ ∃ r ∈ rs, r.1 ≤ i ∧ i < r.1 + r.2 := by
  simp only [idxs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, t, ht, e⟩ ↦ ⟨r, hr, by omega, by omega⟩, fun ⟨r, hr, h1, h2⟩ ↦ ⟨r, hr, i - r.1, by omega, by omega⟩⟩

theorem inRs_iff {rs : List (Nat × Nat)} {i : Nat} : inRs rs i = true ↔ i ∈ idxs rs := by
  simp only [mem_idxs, inRs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- A template with other words that hold. -/
theorem AtCut.withWords [Kraken.Labels] {V : Nat → BitVec 64} {m : MachineData} {T : CutT} (h : AtCut lay T V m) {ws : List Write}
    (hw : ∀ w ∈ ws, ∀ i < w.n, m.dmem.get? ((lay.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (lay.env m V)) i)) :
    AtCut lay ⟨T.regs, ws, T.vregs⟩ V m :=
  ⟨h.1, { h.2 with known := hw }⟩

/-- The place of word `i`: its region, with its base and size, and its offset. -/
theorem wAt_place [Kraken.Labels] (m : MachineData) (V : Nat → BitVec 64) {i : Nat} (hi : i < 4540) (v : Sym) :
    ∃ r o sz b, wAt i v = ⟨r, 8 * o, 8, v⟩ ∧ (lay.env m V).regions[r]? = some (b, sz) ∧ 8 * o + 8 ≤ sz ∧ (if r = 0 then 0 else 788) + o = i := by
  unfold wAt
  split
  · exact ⟨0, i, 6304, _, rfl, rfl, by omega, by simp⟩
  · exact ⟨1, i - 788, 30016, _, rfl, rfl, by omega, by simp; omega⟩

/-- A jump table's entry, its region read-only. -/
theorem jtWords_place [Kraken.Labels] (m : MachineData) (V : Nat → BitVec 64) {w : Write} (h : w ∈ jtWords) :
    closedB w.v = true ∧ ∃ b, (lay.env m V).regions[w.r]? = some (b, 16) ∧ w.r ∈ lay.ro ∧ w.off + w.n ≤ 16 := by
  simp only [jtWords, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨t, ht, j, hj, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  interval_cases t
  · exact ⟨_, rfl, by simp [lay], by show 4 * j + 4 ≤ 16; omega⟩
  · exact ⟨_, rfl, by simp [lay], by show 4 * j + 4 ≤ 16; omega⟩

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {mA mB : MachineData} {S : SState} {wr : List (Nat × Nat)}

/-- A word that no write covers is the cut's. -/
theorem kept_byte (hwf : (lay.env mA V).WFRo) (hm : Match (lay.env mA V) S mB) (hleaf : leafOk lay S = true) (hcov : S.mem.all (wCov wr) = true)
    {r o sz : Nat} {b : BitVec 64} (hR : (lay.env mA V).regions[r]? = some (b, sz)) (hle : 8 * o + 8 ≤ sz)
    (hn : inRs wr ((if r = 0 then 0 else 788) + o) = false) {t : Nat} (ht : t < 8) :
    mB.dmem.get? (b + BitVec.ofNat 64 (8 * o + t)) = mA.dmem.get? (b + BitVec.ofNat 64 (8 * o + t)) := by
  refine hm.get?_mem0_ro hwf ?_
  rintro ⟨w, hw, b', sz', hR', h1, h2⟩
  obtain ⟨hro, b'', sz'', hR'', hle'⟩ := leafOk_mem (m := mA) (V := V) hleaf w hw
  rw [hR'] at hR''
  cases hR''
  have hnb := hwf.noWrap r b sz hR
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  have hc := List.all_eq_true.mp hcov w hw
  by_cases e : w.r = r
  · subst e
    rw [hR] at hR'
    cases hR'
    simp only [wCov, List.all_eq_true, List.mem_range] at hc
    have h := hc (o - w.off / 8) (by omega)
    rw [wIdx, Nat.add_assoc, Nat.add_sub_cancel' (by omega), hn] at h
    cases h
  · have hd := hwf.disjointOf w.r r b' b sz' sz hro e hR' hR
    omega

/-- A word that the check accepts is the next state's. -/
theorem val_byte (hwf : (lay.env mA V).WFRo) (hm : Match (lay.env mA V) S mB) (hat : lay.at mB V = lay.at mA V)
    {r o sz : Nat} {b : BitVec 64} (hR : (lay.env mA V).regions[r]? = some (b, sz)) (hle : 8 * o + 8 ≤ sz) {v : Sym} (hv : closedB v = true)
    (hx : xeqK 8 (loadSym (S.mem ++ S.known) r (8 * o) 8) v = true) {t : Nat} (ht : t < 8) :
    mB.dmem.get? (b + BitVec.ofNat 64 (8 * o + t)) = some (byteOf (v.eval (lay.env mB V)) t) := by
  have hmK := hm.withKnownMemory
  rw [hmK.mem r b sz hR (8 * o + t) (by omega), memByte_eq_ro hwf hR (by omega), ← Match.byteOf_loadSym hmK hwf hR hle (by decide) ht,
    eval_closed_at hat hv]
  exact congrArg (fun x ↦ some (byteOf x t)) (xeqK_sound hx)

/-- **The words after a segment.** -/
theorem seg_words {s s' : St} {T : CutT} (hA : AtSt s V mA) (hN : AtCut lay T V mA) (hm : Match (lay.env mA V) S mB) (hedge : edgeOk lay S ⟨s'.regs, [], s'.vregs⟩ = true)
    (hleaf : leafOk lay S = true) (hcov : S.mem.all (wCov wr) = true) (hval : (idxs wr).all (valOk S s'.f) = true)
    (hfr : ∀ i < 4540, inRs wr i = false → ∀ v, s'.f i = some v → s.f i = some v) : AtSt s' V mB := by
  have hk := leaf_keeps hN hm hedge hleaf
  have hat : lay.at mB V = lay.at mA V := hk.1
  have hbase : ∀ {r b sz}, (lay.env mA V).regions[r]? = some (b, sz) → (lay.env mB V).base r = b := fun {r b sz} h ↦
    Env.base_eq (n := sz) (by rw [Layout.env_regions, hat]; exact h)
  have hcl : ∀ i < 4540, ∀ v, s'.f i = some v → closedB v = true := fun i hi v hv ↦ by
    by_cases hr : inRs wr i = true
    · have h := List.all_eq_true.mp hval i (inRs_iff.mp hr)
      rw [valOk, hv] at h
      exact (Bool.and_eq_true_iff.mp h).1
    · exact hA.2 i hi v (hfr i hi (Bool.eq_false_iff.mpr hr) v hv)
  refine ⟨AtCut.withWords (hN.edge hm hedge) fun w hw t ht ↦ ?_, hcl⟩
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨i, hi, v, hv, rfl⟩ := mem_wordsOf hw
    have hi := List.mem_range.mp hi
    obtain ⟨r, o, sz, b, e, hR, hle, ei⟩ := wAt_place mA V hi v
    have hAw := fun h : s.f i = some v ↦ hA.1.word (List.mem_append_left _ (wordsOf_mem (List.mem_range.mpr hi) h)) (i := t)
    have hvb := List.all_eq_true.mp hval i
    rw [valOk, hv] at hvb
    dsimp only at hvb
    rw [e] at ht hAw hvb ⊢
    dsimp only at ht hAw hvb ⊢
    rw [hbase hR]
    by_cases hr : inRs wr i = true
    · have h := Bool.and_eq_true_iff.mp (hvb (inRs_iff.mp hr))
      exact val_byte hN.1 hm hat hR hle h.1 h.2 ht
    · have hr := Bool.eq_false_iff.mpr hr
      rw [kept_byte hN.1 hm hleaf hcov hR hle (by rw [ei]; exact hr) ht, eval_closed_at hat (hcl i hi v hv)]
      have h := hAw (hfr i hi hr v hv) ht
      rwa [Env.base_eq hR] at h
  · obtain ⟨hc, b, hR, hro, hle⟩ := jtWords_place mA V hw
    have h := hA.1.word (List.mem_append_right _ hw) ht
    rw [Env.base_eq hR] at h
    rw [hbase hR, hk.2.2.1 w.r b 16 hR hro (w.off + t) (by omega), eval_closed_at hat hc]
    exact h

end

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {k : Nat}

/-- **A segment**: from the state `s` at directive `i` the machine reaches `s'` at directive `j`, the regions where they were and the memory outside them kept. -/
theorem seg_ok (hp : Placed code k) {s s' : St} {i j : Nat} {need wr : List (Nat × Nat)} {stp : Step} (h : segOk s i need wr s' j stp = true)
    (hfr : ∀ i < 4540, inRs wr i = false → ∀ v, s'.f i = some v → s.f i = some v) (hJ : JumpsOk V [stp]) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hA : AtSt s V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧ AtSt s' V st'.data ∧ Keeps lay V st.data st'.data) st := by
  unfold segOk at h
  split at h
  · rename_i lf hrun
    simp only [Bool.and_eq_true] at h
    obtain ⟨hneed, hstop, hedge, hleaf, hcov, hval⟩ := h
    have hN : AtCut lay (s.narrow need) V st.data := hA.1.withWords fun w hw t ht ↦ hA.1.word (by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨i, hi, v, hv, rfl⟩ := mem_wordsOf hw
        obtain ⟨r, hr, h1, h2⟩ := mem_idxs.mp hi
        have h3 := of_decide_eq_true (List.all_eq_true.mp hneed r hr)
        exact List.mem_append_left _ (wordsOf_mem (List.mem_range.mpr (by omega)) hv)
      · exact List.mem_append_right _ hw) ht
    have hends : (∀ env, lf.stop.RetOk env k) ∧ ∀ env st', env.vars = V → lf.stop.Ok env k st' → st'.pc = Host.addrOf (k + j) := by
      revert hstop
      cases lf.stop with
      | «at» j' =>
        intro hstop
        simp only [stopB, Bool.and_eq_true, beq_iff_eq] at hstop
        obtain ⟨-, rfl⟩ := hstop
        exact ⟨fun _ ↦ trivial, fun _ _ _ h ↦ h⟩
      | jmpAt t =>
        intro hstop
        cases stp with
        | «at» => cases hstop
        | jmp t' l j' =>
          simp only [stopB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstop
          obtain ⟨⟨rfl, rfl⟩, hl⟩ := hstop
          exact ⟨fun _ ↦ trivial, fun env st' hv hok ↦ (Stop.Ok.jmpAt_pc hok (hJ _ List.mem_cons_self env hv)).trans (hp.label hl)⟩
      | _ => intro hstop; cases hstop
    refine walk_thenC hp hrun hN.1 ⟨hends.1 _, trivial⟩ hC hpc hN.2 ⟨fun st' ⟨hm, _, hok⟩ ↦ .done _ ?_, trivial⟩
    exact ⟨hends.2 _ _ rfl hok, seg_words hA hN hm hedge hleaf hcov hval hfr, leaf_keeps hN hm hedge hleaf⟩
  · cases h

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
