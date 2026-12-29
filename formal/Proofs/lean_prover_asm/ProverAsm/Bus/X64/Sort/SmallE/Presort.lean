module

public import ProverAsm.Bus.X64.Sort.SmallE.Entry

/-!
# `small_sort_general<(usize, F192)>`: the presort's `sort4_stable`s

What the picks evaluate to (`ev_picks`): over a region at element `o` of the slice, `sort4_stable`'s choices
`s4 (ltE xs) o`. `s8_step`: from `s8` to `q1`, the first group's picks the ghosts `22` to `25`. `q1_step`: the first
group's three below its maximum to the scratch, the second group's picks the ghosts `26`, `27`, `29`, `30`.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The picks' values -/

/-- `is_less` on indices is the keys' order. -/
theorem ltI_eq (xs : List TE) (i j : Nat) : ltE xs i j = decide (kw ueKey xs i < kw ueKey xs j) := rfl

/-- `c + (b + d)`. -/
theorem add_in (b : BitVec 64) (c d : Nat) :
    BitVec.ofNat 64 c + (b + BitVec.ofNat 64 d) = b + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.ofNat_add]; ac_rfl

/-- `c + (d + b)`. -/
theorem add_in' (b : BitVec 64) (c d : Nat) :
    BitVec.ofNat 64 c + (BitVec.ofNat 64 d + b) = b + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.ofNat_add]; ac_rfl

section
variable [Kraken.Labels] {E : Env} {xs : List TE} {v : BitVec 64} {r o nr : Nat}

/-- A comparison of two keys. -/
theorem ev_cmpk (hv : ElemsAt UsizeEAt 32 E.mem0 v xs) {x y : Sym} {i j : Nat} (hi : i < xs.length)
    (hj : j < xs.length) (hx : x.eval E = kb ueKey xs i) (hy : y.eval E = kb ueKey xs j) :
    (SBool.cmp .ult .W64 x y).eval E = ltE xs i j := by
  rw [ev_ult, hx, hy, kb_toNat (K := ueKey) hv hi, kb_toNat (K := ueKey) hv hj, ltI_eq]

variable (hb : E.regions[r]? = some (el v o, nr)) (hv : ElemsAt UsizeEAt 32 E.mem0 v xs)
  (ho : o + 4 ≤ xs.length)
include hb hv ho

/-- The group's key `j`. -/
theorem key_at {j : Nat} (hj : j < 4) : E.load r (32 * j) 8 = kb ueKey xs (o + j) :=
  load_key (K := ueKey) hb hv (by omega) (by rw [addr_add]; congr 2; ring)

theorem ev_c1 : (c1 r).eval E = ltE xs (o + 1) o :=
  ev_cmpk hv (by omega) (by omega) (key_at hb hv ho (j := 1) (by omega)) (key_at hb hv ho (j := 0) (by omega))

theorem ev_c2 : (c2 r).eval E = ltE xs (o + 3) (o + 2) :=
  ev_cmpk hv (by omega) (by omega) (key_at hb hv ho (j := 3) (by omega)) (key_at hb hv ho (j := 2) (by omega))

/-- `a`'s index. -/
abbrev iA (xs : List TE) (o : Nat) : Nat := if ltE xs (o + 1) o then o + 1 else o

abbrev iB (xs : List TE) (o : Nat) : Nat := if ltE xs (o + 1) o then o else o + 1

abbrev iC (xs : List TE) (o : Nat) : Nat := if ltE xs (o + 3) (o + 2) then o + 3 else o + 2

abbrev iD (xs : List TE) (o : Nat) : Nat := if ltE xs (o + 3) (o + 2) then o + 2 else o + 3

theorem ev_kA : (kA r).eval E = kb ueKey xs (iA xs o) := by
  show E.load r (0 + ((o32 (c1 r)).eval E).toNat) 8 = _
  rw [ev_o32, ev_c1 hb hv ho]
  unfold iA
  cases ltE xs (o + 1) o
  · simpa using key_at hb hv ho (j := 0) (by omega)
  · simpa using key_at hb hv ho (j := 1) (by omega)

theorem ev_kB : (kB r).eval E = kb ueKey xs (iB xs o) := by
  show E.load r (0 + ((o32 (.not (c1 r))).eval E).toNat) 8 = _
  rw [ev_o32, ev_not, ev_c1 hb hv ho]
  unfold iB
  cases ltE xs (o + 1) o
  · simpa using key_at hb hv ho (j := 1) (by omega)
  · simpa using key_at hb hv ho (j := 0) (by omega)

theorem ev_kC : (kC r).eval E = kb ueKey xs (iC xs o) := by
  show E.load r (64 + ((o32t (c2 r)).eval E).toNat) 8 = _
  rw [ev_o32t, ev_c2 hb hv ho]
  unfold iC
  cases ltE xs (o + 3) (o + 2)
  · simpa using key_at hb hv ho (j := 2) (by omega)
  · simpa using key_at hb hv ho (j := 3) (by omega)

theorem ev_kD : (kD r).eval E = kb ueKey xs (iD xs o) := by
  show E.load r (0 + ((o32x (c2 r)).eval E).toNat) 8 = _
  rw [ev_o32x, ev_c2 hb hv ho]
  unfold iD
  cases ltE xs (o + 3) (o + 2)
  · simpa using key_at hb hv ho (j := 3) (by omega)
  · simpa using key_at hb hv ho (j := 2) (by omega)

theorem ev_c3 : (c3 r).eval E = ltE xs (iC xs o) (iA xs o) :=
  ev_cmpk hv (by unfold iC; split <;> omega) (by unfold iA; split <;> omega) (ev_kC hb hv ho) (ev_kA hb hv ho)

theorem ev_c4 : (c4 r).eval E = ltE xs (iD xs o) (iB xs o) :=
  ev_cmpk hv (by unfold iD; split <;> omega) (by unfold iB; split <;> omega) (ev_kD hb hv ho) (ev_kB hb hv ho)

variable {pa pb pc pd : Sym} (hpa : pa.eval E = el v (iA xs o)) (hpb : pb.eval E = el v (iB xs o))
  (hpc : pc.eval E = el v (iC xs o)) (hpd : pd.eval E = el v (iD xs o))
include hpa hpb hpc hpd

/-- **The picks** are `s4`'s. -/
theorem ev_picks : (minS r pa pb pc pd).eval E = el v (s4 (ltE xs) o).1 ∧
    (ulS r pa pb pc pd).eval E = el v (s4 (ltE xs) o).2.1 ∧
    (urS r pa pb pc pd).eval E = el v (s4 (ltE xs) o).2.2.1 ∧
    (maxS r pa pb pc pd).eval E = el v (s4 (ltE xs) o).2.2.2 := by
  have e3 := ev_c3 hb hv ho
  have e4 := ev_c4 hb hv ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (if (c3 r).eval E then pc.eval E else pa.eval E) = _
    rw [e3, hpa, hpc]; simp only [s4]; split_ifs <;> rfl
  · show (if (c3 r).eval E then pa.eval E else if (c4 r).eval E then pc.eval E else pb.eval E) = _
    rw [e3, e4, hpa, hpb, hpc]; simp only [s4]; split_ifs <;> rfl
  · show (if (c4 r).eval E then pd.eval E else if (c3 r).eval E then pb.eval E else pc.eval E) = _
    rw [e3, e4, hpb, hpc, hpd]; simp only [s4]; split_ifs <;> rfl
  · show (if (!(c4 r).eval E) = true then pd.eval E else pb.eval E) = _
    rw [e4, hpb, hpd]
    cases h : ltE xs (iD xs o) (iB xs o) <;> simp [s4, h]

end

section
variable [Kraken.Labels] {E : Env} {xs : List TE} {v : BitVec 64} {r o nr : Nat}
  (hb : E.regions[r]? = some (el v o, nr)) (hv : ElemsAt UsizeEAt 32 E.mem0 v xs) (ho : o + 4 ≤ xs.length)
include hb hv ho

/-- The addresses from `v + 32 o`, the offset added after the base. -/
theorem ev_pts {b : Sym} (hbs : b.eval E = el v o) :
    (addS b (o32 (c1 r))).eval E = el v (iA xs o) ∧ (addS b (o32 (.not (c1 r)))).eval E = el v (iB xs o) ∧
      (addS b (o32x (c2 r))).eval E = el v (iD xs o) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ev_addS, hbs]
  · rw [ev_o32, ev_c1 hb hv ho]; unfold iA
    cases ltE xs (o + 1) o
    · exact BitVec.add_zero _
    · exact el_add v o 1
  · rw [ev_o32, ev_not, ev_c1 hb hv ho]; unfold iB
    cases ltE xs (o + 1) o
    · exact el_add v o 1
    · exact BitVec.add_zero _
  · rw [ev_o32x, ev_c2 hb hv ho]; unfold iD
    cases ltE xs (o + 3) (o + 2)
    · exact el_add v o 3
    · exact el_add v o 2

/-- `c`'s address, from the first group's base. -/
theorem ev_pc1 {b : Sym} (hbs : b.eval E = el v o) :
    (addS (.lit 64) (addS b (o32t (c2 r)))).eval E = el v (iC xs o) := by
  rw [ev_addS, ev_addS, ev_lit, hbs, ev_o32t, ev_c2 hb hv ho]; unfold iC
  cases ltE xs (o + 3) (o + 2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, add_in]; exact el_add v o 2
  · simp only [↓reduceIte]
    rw [add_in]; exact el_add v o 3

/-- `c`'s address, from the second group's base. -/
theorem ev_pc2 {b : Sym} (hbs : b.eval E = el v o) :
    (addS (.lit 64) (addS (o32t (c2 r)) b)).eval E = el v (iC xs o) := by
  rw [ev_addS, ev_addS, ev_lit, hbs, ev_o32t, ev_c2 hb hv ho]; unfold iC
  cases ltE xs (o + 3) (o + 2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, add_in']; exact el_add v o 2
  · simp only [↓reduceIte]
    rw [add_in']; exact el_add v o 3

end

/-! ## Aliases -/

section
variable [Kraken.Labels] {E : Env}

/-- An element's aliases at its ghost `j`: its base and its lanes' sums. -/
theorem al_elA {j r : Nat} (h : E.regions[r]? = some (E.vars j, 32)) :
    ∀ q ∈ elA (.var j) r, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [elA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show E.vars j = _; rw [Env.base_eq h]; exact (z0 _).symm
  · show E.vars j + BitVec.ofNat 64 8 = _ + BitVec.ofInt 64 8
    rw [Env.base_eq h]; rfl
  · show E.vars j + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = _ + BitVec.ofInt 64 16
    rw [Env.base_eq h, BitVec.add_assoc]; rfl

end

/-! ## The presort's cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- **A presort cut's ghosts**: `n`, `v`, the frame, `v[h]`, the scratch, its `[h]`, by the cut's aliases. -/
theorem s_ghosts (hpre : Pre rt S σ xs m0) {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k S xs m0 B P g st) {sz : Nat} {rest : List (Nat × Nat)}
    (hrs : B.rs = [fr, (5, sz), (19, sz), (20, sz), (21, sz)] ++ rest)
    (hvH : B.S.aliases.lookup vH = some (2, 0)) (hsc : B.S.aliases.lookup (.ptr 0 (-1544)) = some (3, 0))
    (hspH : B.S.aliases.lookup spH = some (4, -64)) :
    g 4 = BitVec.ofNat 64 xs.length ∧ g 5 = reg m0 .rdi ∧ g 17 = rspOf m0 - BitVec.ofNat 64 48 ∧
      g 19 = el (reg m0 .rdi) (hl xs) ∧ g 20 = sp m0 ∧ g 21 = el (sp m0) (hl xs) := by
  have hlb := len_bound hpre
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base17 hA
  obtain ⟨r0, -, r2, r3, r4⟩ := regs_s (k := k) (g' := g) (d := st.data) hrs
  have h0 : (B.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [r0, e17]
  have a2 := hA.m.aliases _ _ _ hvH
  have a3 := hA.m.aliases _ _ _ hsc
  have a4 := hA.m.aliases _ _ _ hspH
  rw [z0, Env.base_eq r2, ev_vH e5 e4 (by omega)] at a2
  rw [z0, Env.base_eq r3, ev_sc h0] at a3
  rw [Env.base_eq r4, ev_spH h0 e4 (by omega), sp64] at a4
  have a4' := congrArg (· - BitVec.ofInt 64 (-64)) a4
  simp only [BitVec.add_sub_cancel] at a4'
  exact ⟨e4, e5, e17, a2.symm, a3.symm, by rw [el_sp]; exact a4'.symm⟩

/-- The frame's dirty bytes and a leaf's frame writes are the next cut's dirty bytes. -/
theorem cov_frD {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData} {b : BitVec 64}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} (hA0 : (A.envAt k g d).regions[0]? = some (b, 56))
    (hB0 : (B.envAt k g' d').regions[0]? = some (b, 56)) (hdA : A.dirty = frD) (hdB : B.dirty = frD)
    (hH : ∀ a, H g a → H' g' a) :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ limF) a ∨ H g a → InLim (B.envAt k g' d') B.dirty a ∨ H' g' a :=
  fun a h => h.elim (fun h => .inl (by
    rw [hdB]; rw [hdA] at h
    rcases inLim_append.mp h with h | h <;> exact frD_move hA0 hB0 h)) fun h => .inr (hH a h)

/-- **The first `sort4_stable`'s comparisons**: from `s8` to `q1`, its picks the ghosts `22` to `25`. -/
theorem s8_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 s8 (PS8 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S xs m0 q1 (PQ1 rt σ xs m0) g' st') st := by
  obtain ⟨⟨hdf, hinv⟩, hv, h8⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  obtain ⟨e4, e5, e17, e19, e20, e21⟩ := s_ghosts hpre hA (rest := []) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS8 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hb, hv'⟩ := base_leaf hpre hSt hA rfl hdf hinv hv hm (ww_edge okS8Q1)
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, -, hA0, -, -, -, -, hE1, -, -, -⟩ :=
    env_s (k := k) (d := st.data) (rest := []) (B := s8) rfl e4 e5 e17 e19 e20 e21
  have hbs : (Sym.var 5).eval (s8.envAt k g st.data) = el (reg m0 .rdi) 0 := by
    show g 5 = _; rw [e5, el0]
  obtain ⟨qa, qb, qd⟩ := ev_pts hE1 hv (by omega) hbs
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks hE1 hv (by omega) qa qb (ev_pc1 hE1 hv (by omega) hbs) qd
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltE xs) 0
  obtain ⟨w1, w2, w3, w4⟩ := wS8_picks
  let g' := gOf (σQ1 wS8.S0) (s8.envAt k g st.data)
  have f22 : g' 22 = el (reg m0 .rdi) (s4 (ltE xs) 0).1 := by
    show (rg wS8.S0 .rdx).eval _ = _; rw [w1]; exact p1
  have f23 : g' 23 = el (reg m0 .rdi) (s4 (ltE xs) 0).2.1 := by
    show (rg wS8.S0 .r15).eval _ = _; rw [w2]; exact p2
  have f24 : g' 24 = el (reg m0 .rdi) (s4 (ltE xs) 0).2.2.1 := by
    show (rg wS8.S0 .r9).eval _ = _; rw [w3]; exact p3
  have f25 : g' 25 = el (reg m0 .rdi) (s4 (ltE xs) 0).2.2.2 := by
    show (rg wS8.S0 .rcx).eval _ = _; rw [w4]; exact p4
  have f4 : g' 4 = _ := e4
  have f5 : g' 5 = _ := e5
  have f17 : g' 17 = _ := e17
  have f19 : g' 19 = _ := e19
  have f20 : g' 20 = _ := e20
  have f21 : g' 21 = _ := e21
  obtain ⟨q4, q5, q0, b1, b2, b3, b4, -, -, q3, -⟩ :=
    env_s (k := k) (d := st'.data) (rest := [22, 23, 24, 25].map (·, 32)) (B := q1) rfl f4 f5 f17 f19 f20 f21
  have hrq : ∀ r, (q1.envAt k g' st'.data).regions[r]? = (q1.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get q1.toCut g'
  have hgs : ∀ j ∈ [22, 23, 24, 25], ∃ i < xs.length, g' j = el (reg m0 .rdi) i := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, f22⟩
    · exact ⟨_, by omega, f23⟩
    · exact ⟨_, by omega, f24⟩
    · exact ⟨_, by omega, f25⟩
  have hfr : Fresh2 m0 st'.data (Out S 48 m0) q1 g' 1 :=
    s_fresh hpre hSt hk (L := false) (gs := [22, 23, 24, 25]) rfl rfl rfl (by decide) (by decide) (by omega)
      (by omega) f17 f5 (fun h => absurd h (by decide)) f19 f20 f21 hgs
  have hal : ∀ q ∈ q1.aliases, q.1.eval (q1.envAt k g' st'.data) =
      (q1.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [q1, List.mem_append] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · exact al_P 4 (by omega) q4 q5 q0 b1 b2 b3 b4 q hq
    all_goals exact al_elA (by rw [hrq]; rfl) q hq
  have hbd : ∀ q ∈ q1.bounds, (q.1.eval (q1.envAt k g' st'.data)).toNat < q.2 := bdG_ok _ 2
  have hP : PQ1 rt σ xs m0 g' st'.data := ⟨⟨hb, hv', h8⟩, f22, f23, f24, f25⟩
  have hcov := cov_frD (k := k) (H := Hs m0 32 xs.length) (H' := Hs m0 32 xs.length) hA0 q0 (A := s8) (B := q1)
    rfl rfl fun _ h => h
  have hN : AtP k S xs m0 q1 (PQ1 rt σ xs m0) g' st' :=
    At2.next (B := q1) (σ := σQ1 wS8.S0) (p := 5) hA hm hpc okS8Q1 (fun r hr => hfr r (by omega)) hal hbd hcov hP
  exact .done _ ⟨g', hN⟩

/-! ## Leaves that write the stack -/

/-- **The runtime and the slice across a leaf** whose writes lie on the stack. -/
theorem leaf_stack (hpre : Pre rt S σ xs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hst : ∀ a, InLim (c.envAt k g st.data) lim a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8)
    (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs) :
    rt.Inv σ st'.data.dmem ∧ EAt st'.data (reg m0 .rdi) xs := by
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, ElemsAt.of_eq usizeEAt_local hv fun i hi =>
    hso _ fun ha => slice_off_frame hpre.1 le_rfl hi (hst _ ha)⟩
  obtain ⟨h1, h2⟩ := hst a ha
  exact frame_not_own hpre.1 le_rfl h1 h2 ho

omit [Host] in
/-- A leaf's ranges in stack regions: each region at `b` with the range's end on the stack. -/
theorem inLim_stack [Kraken.Labels] {E : Env} {lim : List (Nat × Nat × Nat)}
    (h : ∀ q ∈ lim, ∃ b n, E.regions[q.1]? = some (b, n) ∧ (rspOf m0).toNat - S ≤ b.toNat ∧
      b.toNat + q.2.2 ≤ (rspOf m0).toNat + 8) :
    ∀ a, InLim E lim a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  intro a ⟨q, hq, b, n, hb, h1, h2⟩
  obtain ⟨b', n', hb', h3, h4⟩ := h q hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  omega

/-- A byte of the locals or the scratch is outer memory. -/
theorem out_of_lc (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {a : BitVec 64} (h1 : (lc m0).toNat ≤ a.toNat)
    (h2 : a.toNat < (lc m0).toNat + 1608) : Out S 48 m0 a := by
  obtain ⟨hS0, hS, hS1⟩ := stk hpre hSt
  rw [lc_toNat (by omega)] at h1 h2
  unfold Out
  rw [inRange_iff (by rw [rsp_sub hS]; omega), rsp_sub hS]
  omega

/-- **A leaf that writes the frame and a region of the locals or the scratch**: the bytes it may change are the next
cut's frame's dirty bytes or the outer memory. -/
theorem cov_lc (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A B : Cut2} {g g' : Nat → BitVec 64}
    {d d' : MachineData} {b : BitVec 64} (hA0 : (A.envAt k g d).regions[0]? = some (b, 56))
    (hB0 : (B.envAt k g' d').regions[0]? = some (b, 56)) (hdA : A.dirty = frD) (hdB : B.dirty = frD)
    {rest : List (Nat × Nat × Nat)}
    (hrest : ∀ q ∈ rest, ∃ o n, (A.envAt k g d).regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608) :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ (frD ++ rest)) a ∨ Hs m0 32 xs.length g a →
      InLim (B.envAt k g' d') B.dirty a ∨ Hs m0 32 xs.length g' a ∨ Out S 48 m0 a := by
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  intro a h
  rcases h with h | h
  · rw [hdA, ← List.append_assoc] at h
    rcases inLim_append.mp h with h | h
    · rw [hdB]
      exact .inl (by rcases inLim_append.mp h with h | h <;> exact frD_move hA0 hB0 h)
    · obtain ⟨q, hq, b', n', hb, h1, h2⟩ := h
      obtain ⟨o, n, hr, ho⟩ := hrest q hq
      rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [lc_add_toNat (by omega) (by omega)] at h1 h2
      exact .inr (.inr (out_of_lc hpre hSt (by omega) (by omega)))
  · exact .inr (.inl h)

omit [Host] in
/-- Element `i` of the slice, its value by `getD`. -/
theorem elem_at {d : MachineData} (hv : EAt d (reg m0 .rdi) xs) {i : Nat} (hi : i < xs.length) :
    UsizeEAt d.dmem (el (reg m0 .rdi) i + BitVec.ofNat 64 0) (xs.getD i default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact hv i hi

omit [Host] in
/-- The first group's three below its maximum, as `sort4_stable` stores them. -/
theorem grp_take3 (xs : List TE) : (grpE xs 0).take 3 =
    let s := s4 (ltE xs) 0
    [xs.getD s.1 default, xs.getD (if ltE xs s.2.2.1 s.2.1 then s.2.2.1 else s.2.1) default,
      xs.getD (if ltE xs s.2.2.1 s.2.1 then s.2.1 else s.2.2.1) default] := rfl

omit [Host] in
/-- **An element a leaf copies**: word `w` the load of word `w` of the element at the base of region `r'`. -/
theorem put_at [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {src : Nat → Sym} (hc : cpE Sy r o src = true)
    (hon : o + 32 ≤ n) {r' : Nat} (hsrc : ∀ w, 8 * w < 32 → (src w).eval E = E.load r' (8 * w) 8) {x : TE}
    (hx : UsizeEAt E.mem0 (E.base r' + BitVec.ofNat 64 0) x) : UsizeEAt d.dmem (b + BitVec.ofNat 64 o) x :=
  put_elem usizeEAt_moves usizeEAt_mapped hm hr hc hon (o' := 0) (fun w hw => by rw [Nat.zero_add]; exact hsrc w hw)
    hx

/-- **The first `sort4_stable`'s stores, the second's comparisons**: from `q1` to `q2`, the first group's three
below its maximum in the scratch, the second group's picks the ghosts `29`, `27`, `26`, `30`. -/
theorem q1_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 q1 (PQ1 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S xs m0 q2 (PQ2 rt σ xs m0) g' st') st := by
  obtain ⟨⟨⟨hdf, hinv⟩, hv, h8⟩, h22, h23, h24, h25⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  obtain ⟨e4, e5, e17, e19, e20, e21⟩ := s_ghosts hpre hA (rest := [22, 23, 24, 25].map (·, 32)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  let E := q1.envAt k g st.data
  obtain ⟨-, -, hA0, -, -, -, -, hE1, hE2, hE3, -⟩ :=
    env_s (k := k) (d := st.data) (rest := [22, 23, 24, 25].map (·, 32)) (B := q1) rfl e4 e5 e17 e19 e20 e21
  have hrA : ∀ r, E.regions[r]? = (q1.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get q1.toCut g
  have hsp : sp m0 = lc m0 + BitVec.ofNat 64 64 := sp_lc m0
  -- the writes: the frame and the scratch's first `128` bytes, on the stack
  have hst : ∀ a, InLim E (limR 3 0 128) a → (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
    refine inLim_stack fun q hq => ?_
    simp only [limR, frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨_, _, hA0, ?_, ?_⟩ <;> rw [rsp_sub (by omega)] <;> (try dsimp only) <;> omega
    · refine ⟨_, _, hE3, ?_, ?_⟩ <;> rw [hsp, lc_add_toNat (by omega) (by omega), lc_toNat (by omega)] <;>
        (try dsimp only) <;>
        omega
  obtain ⟨hinv', hv'⟩ := leaf_stack hpre hA hm (ww_edge okQ1Q2) hst hinv hv
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- the first group's picks and the fifth comparison
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltE xs) 0
  have hr5 : E.regions[5]? = some (el (reg m0 .rdi) (s4 (ltE xs) 0).1, 32) := by
    rw [hrA]; show some (g 22, 32) = _; rw [h22]
  have hr6 : E.regions[6]? = some (el (reg m0 .rdi) (s4 (ltE xs) 0).2.1, 32) := by
    rw [hrA]; show some (g 23, 32) = _; rw [h23]
  have hr7 : E.regions[7]? = some (el (reg m0 .rdi) (s4 (ltE xs) 0).2.2.1, 32) := by
    rw [hrA]; show some (g 24, 32) = _; rw [h24]
  have key : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 32) → i < xs.length →
      E.load r 0 8 = kb ueKey xs i := fun hr hi => load_key (K := ueKey) hr hv hi (by rw [Nat.add_zero]; exact z0 _)
  have hc5 : c5q.eval E = ltE xs (s4 (ltE xs) 0).2.2.1 (s4 (ltE xs) 0).2.1 :=
    ev_cmpk hv (by omega) (by omega) (key hr7 (by omega)) (key hr6 (by omega))
  have hb5 := Env.base_eq hr5
  have hb6 := Env.base_eq hr6
  have hb7 := Env.base_eq hr7
  -- the copies
  have hcq := cQ1
  simp only [Bool.and_eq_true] at hcq
  obtain ⟨⟨k0, k1⟩, k2⟩ := hcq
  have sel : ∀ (ra rb : Nat), ∀ w, 8 * w < 32 → (iteW c5q ra rb w).eval E =
      E.load (if c5q.eval E then ra else rb) (8 * w) 8 := fun ra rb w _ => ev_iteLoad c5q ra rb (8 * w)
  have c0 : UsizeEAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (32 * 0)) (xs.getD (s4 (ltE xs) 0).1 default) :=
    put_at hm hE3 k0 (by omega) (fun w _ => rfl) (by rw [hb5]; exact elem_at hv (by omega))
  have c1 : UsizeEAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (32 * 1))
      (xs.getD (if ltE xs (s4 (ltE xs) 0).2.2.1 (s4 (ltE xs) 0).2.1 then (s4 (ltE xs) 0).2.2.1
        else (s4 (ltE xs) 0).2.1) default) := by
    refine put_at hm hE3 k1 (by omega) (sel 7 6) ?_
    rw [hc5]
    cases ltE xs (s4 (ltE xs) 0).2.2.1 (s4 (ltE xs) 0).2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hb6]; exact elem_at hv (by omega)
    · simp only [↓reduceIte]; rw [hb7]; exact elem_at hv (by omega)
  have c2 : UsizeEAt st'.data.dmem (sp m0 + BitVec.ofNat 64 (32 * 2))
      (xs.getD (if ltE xs (s4 (ltE xs) 0).2.2.1 (s4 (ltE xs) 0).2.1 then (s4 (ltE xs) 0).2.1
        else (s4 (ltE xs) 0).2.2.1) default) := by
    refine put_at hm hE3 k2 (by omega) (sel 6 7) ?_
    rw [hc5]
    cases ltE xs (s4 (ltE xs) 0).2.2.1 (s4 (ltE xs) 0).2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hb7]; exact elem_at hv (by omega)
    · simp only [↓reduceIte]; rw [hb6]; exact elem_at hv (by omega)
  have hsc : EAt st'.data (sp m0) ((grpE xs 0).take 3) := by
    rw [grp_take3]
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => exact c0
    | 1, _ => exact c1
    | 2, _ => exact c2
  -- the second group's picks
  have hvH : vH.eval E = el (reg m0 .rdi) (hl xs) := ev_vH e5 e4 (by omega)
  obtain ⟨qa, qb, qd⟩ := ev_pts hE2 hv (o := hl xs) (by omega) hvH
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks hE2 hv (o := hl xs) (by omega) qa qb
    (ev_pc2 hE2 hv (o := hl xs) (by omega) hvH) qd
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltE xs) (hl xs)
  obtain ⟨w1, w2, w3, w4⟩ := wQ1_picks
  let g' := gOf (σQ2 wQ1.S0) E
  have f29 : g' 29 = el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).1 := by
    show (rg wQ1.S0 .r10).eval _ = _; rw [w1]; exact p1
  have f27 : g' 27 = el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).2.1 := by
    show (rg wQ1.S0 .r13).eval _ = _; rw [w2]; exact p2
  have f26 : g' 26 = el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).2.2.1 := by
    show (rg wQ1.S0 .r9).eval _ = _; rw [w3]; exact p3
  have f30 : g' 30 = el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).2.2.2 := by
    show (rg wQ1.S0 .rax).eval _ = _; rw [w4]; exact p4
  have f28 : g' 28 = el (reg m0 .rdi) (s4 (ltE xs) 0).2.2.2 := by
    show (rg wQ1.S0 .rcx).eval _ = _
    rw [wQ1_max]; exact h25
  have f18 : g' 18 = lc m0 := ev_spS hA0
  have f4 : g' 4 = _ := e4
  have f5 : g' 5 = _ := e5
  have f17 : g' 17 = _ := e17
  have f19 : g' 19 = _ := e19
  have f20 : g' 20 = _ := e20
  have f21 : g' 21 = _ := e21
  obtain ⟨q4, q5, q0, b1, b2, b3, b4, -, -, q3, -⟩ := env_s (k := k) (d := st'.data)
    (rest := [(18, 64)] ++ [26, 27, 28, 29, 30].map (·, 32)) (B := q2) rfl f4 f5 f17 f19 f20 f21
  have hrq : ∀ r, (q2.envAt k g' st'.data).regions[r]? = (q2.rs[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    Cut.regions_get q2.toCut g'
  have hgs : ∀ j ∈ [26, 27, 28, 29, 30], ∃ i < xs.length, g' j = el (reg m0 .rdi) i := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, f26⟩
    · exact ⟨_, by omega, f27⟩
    · exact ⟨_, by omega, f28⟩
    · exact ⟨_, by omega, f29⟩
    · exact ⟨_, by omega, f30⟩
  have hfr : Fresh2 m0 st'.data (Out S 48 m0) q2 g' 1 :=
    s_fresh hpre hSt hk (L := true) (gs := [26, 27, 28, 29, 30]) rfl rfl rfl (by decide) (by decide) (by omega)
      (by omega) f17 f5 (fun _ => f18) f19 f20 f21 hgs
  have hal : ∀ q ∈ q2.aliases, q.1.eval (q2.envAt k g' st'.data) =
      (q2.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [q2, List.mem_append] at hq
    rcases hq with ((((((hq | hq) | hq) | hq) | hq) | hq) | hq)
    · exact al_P 4 (by omega) q4 q5 q0 b1 b2 b3 b4 q hq
    · exact al_loc q0 (by rw [Env.base_eq (show (q2.envAt k g' st'.data).regions[5]? = some (g' 18, 64) by
        rw [hrq]; rfl), f18]) q hq
    all_goals exact al_elA (by rw [hrq]; rfl) q hq
  have hbd : ∀ q ∈ q2.bounds, (q.1.eval (q2.envAt k g' st'.data)).toNat < q.2 := fun q hq => by
    simp [q2] at hq
  have hP : PQ2 rt σ xs m0 g' st'.data :=
    ⟨⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', h8⟩, hsc, f28, f29, f27, f26, f30⟩
  have hcov := cov_lc (k := k) hpre hSt (A := q1) (B := q2) (g' := g') (d' := st'.data) hA0 q0 rfl rfl
    (rest := [(3, 0, 128)]) (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact ⟨64, 128, by rw [hE3, hsp], by decide⟩)
  have hN : AtP k S xs m0 q2 (PQ2 rt σ xs m0) g' st' :=
    At2.next_out (B := q2) (σ := σQ2 wQ1.S0) (p := 5) hA hm hpc okQ1Q2 (fun r hr => hfr r (by omega)) hal hbd hcov hP
  exact .done _ ⟨g', hN⟩

end

end

end ProverAsm.Bus.X64.Sort.SmallE
