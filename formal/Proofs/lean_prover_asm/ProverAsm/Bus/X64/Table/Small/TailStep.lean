module

public import ProverAsm.Bus.X64.Table.Small.TailTabs
public import ProverAsm.Bus.X64.Table.Small.GrpLoop
import ProverAsm.Heavy

/-!
# `table_sumcheck::message_small`: the message from the two sums

`tail_step`: the stretch from `.LBB357_40` to the frees writes the two scalars to the result.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT coefT limb limbN sumE coef half den_addT den_append den_coefT half_xor limb_add)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- The eight lanes added. -/
def sumU (f : Nat → F192Unreduced) : F192Unreduced := (List.range 8).foldr (fun l u ↦ (f l).xor u) ⟨0, 0, 0⟩

/-- `eqr`'s eight elements are in the frame as the code arranges them. -/
def EqS (x : Cx) (d : MachineData) (f : Nat → F192) : Prop :=
  ∀ e ∈ eqFr, ∀ j < 4, rdF x d (fL e.1 j) = match e.2.getD j none with | some i => limb (f (i / 3)) (i % 3) | none => 0

/-- The regions of the stretch. -/
abbrev bsT [Kraken.Labels] (x : Cx) (E F Q : BitVec 64) : List (BitVec 64 × Nat) :=
  [(rspOf x.m0 - 1440#64, 1448), ((Kraken.label! smallTbl).toBitVec, 32), (E, 192), (F, 96), (Q, 48)]

def tailCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10]
def tailL : List (Nat × Nat) := [(8, 40), (88, 248), (440, 760), (776, 1384)]

end

theorem tailChain_ok : tailChain.any (sameT · outTab) = true := by heavy_decide

theorem laneSum_op : ∀ c < 3, (laneSum 48 c true).all (fun t ↦ t.1 = 0) = true ∧ (laneSum 56 c true).all (fun t ↦ t.1 = 0) = true := by heavy_decide

theorem eqFr_lt : ∀ e ∈ eqFr, e.2.length = 4 ∧ ∀ j < 4, ∀ i, e.2.getD j none = some i → i < 24 := by decide

public section

private theorem tailD_ok {f0 : Nat → F192} {uA uB : Nat → F192Unreduced} {fs : List (Nat → F192)}
    (h0 : fs.getD 0 (fun _ ↦ ⟨0, 0, 0⟩) = f0) (h1 : fs.getD 1 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uA l)) (h2 : fs.getD 2 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uA l))
    (h3 : fs.getD 3 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE false (uB l)) (h4 : fs.getD 4 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ wE true (uB l))
    (h6 : fs.getD 6 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (f0 l).add (uA l).reduce) (h7 : fs.getD 7 (fun _ ↦ ⟨0, 0, 0⟩) = fun l ↦ (uB l).reduce) (i : Nat) :
    den (limbN (elOf fs)) (tailD i) = limbN (elOf fs) i := by
  have hl : i / 3 % 8 < 8 := by omega
  have hc : i % 3 < 3 := by omega
  have pl : ∀ q l c, (prodN q l c true).all (fun t ↦ t.1 = 0) = true := fun _ _ _ ↦ rfl
  unfold tailD
  simp only
  split
  · rename_i h
    have e : limbN (elOf fs) i = limb ((f0 (i / 3 % 8)).add (uA (i / 3 % 8)).reduce) (i % 3) := by
      unfold limbN
      rw [show i / 3 = 8 * 6 + i / 3 % 8 by omega, elOf_at _ _ hl, h6, show (8 * 6 + i / 3 % 8) % 8 = i / 3 % 8 by omega]
    rw [e, den_append, den_redW (pl _ _ _), den_nm _ _ hc, den_prodN (a := 1) h1 h2 hl hc, den_prodN (a := 1) h1 h2 hl hc, ← limb_reduce _ hc, limb_add]
    have := elOf_at fs 0 hl
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this, h0]
  · split
    · rename_i h
      have e : limbN (elOf fs) i = limb (uB (i / 3 % 8)).reduce (i % 3) := by
        unfold limbN
        rw [show i / 3 = 8 * 7 + i / 3 % 8 by omega, elOf_at _ _ hl, h7, show (8 * 7 + i / 3 % 8) % 8 = i / 3 % 8 by omega]
      rw [e, den_redW (pl _ _ _), den_prodN (a := 3) h3 h4 hl hc, den_prodN (a := 3) h3 h4 hl hc, ← limb_reduce _ hc]
    · exact den_nmT _ i

theorem coef_zero (c : Nat) (h : Bool) : half h (coef ⟨0, 0, 0⟩ c) = 0 := by
  unfold coef half
  split <;> [skip; split] <;> cases h <;> simp

/-- The sum over the lanes. -/
theorem den_laneSum {el : Nat → F192} {q c : Nat} (hc : c < 3) (h : Bool) :
    den (limbN el) (laneSum q c h) = half h (coef (sumU fun l ↦ mulUnreduced (el (q + l)) (el (40 + l))) c) := by
  have z : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
  unfold laneSum sumU
  induction List.range 8 with
  | nil => exact (coef_zero c h).symm
  | cons l L ih =>
    rw [List.foldr_cons, List.foldr_cons, den_addT, ih, den_coefT h _ _ hc, coef_xor, half_xor]
    simp only [sumE, List.foldr, z]

theorem vlookup_app {r : RegMm} {l l' : List (RegMm × List Sym)} {ls : List Sym} (h : vlookup r (l ++ l') = some ls) : (∃ q ∈ l, q.1 = r ∧ q.2 = ls) ∨ vlookup r l' = some ls := by
  induction l with
  | nil => exact .inr h
  | cons q l ih =>
    rw [List.cons_append, vlookup] at h
    split at h
    · rename_i hq
      cases h
      exact .inl ⟨q, List.mem_cons_self, hq, rfl⟩
    · exact (ih h).imp_left fun ⟨q', h1, h2⟩ ↦ ⟨q', List.mem_cons_of_mem _ h1, h2⟩

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

theorem to_fp {bs : List (BitVec 64 × Nat)} {i : Nat} {m0 : MachineData} {vl : List RegMm} {b : Nat → BitVec 64} {tab : Tab} (h : PSt tp bs k i m0 vl b tab st) :
    PSt fp bs k i m0 vl b tab st :=
  ⟨⟨h.kept, h.same, h.keep, h.df, h.tab⟩, h.pc, h.sz, h.lab, h.al, h.wf, Ph.match_S (p := fp) h.sz h.lab (by
    simp only [fp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h.m.regs .rsp _ rfl, h.m.regs .rbx _ rfl⟩) (fun q hq ↦ h.m.bounds _ _ hq) h.al (fun w hw t ht ↦ h.m.known w hw t ht) fun r hr _ h4 h8 ↦ h.hi (vreg_own _ hr) h4 h8⟩

/-- The vector registers `ks` hold their words. -/
def Known (p : Ph) (bs : List (BitVec 64 × Nat)) (ks : List (RegMm × List Sym)) (d : MachineData) : Prop :=
  ∀ q ∈ ks, ∀ j < 8, lane64 (d.zmms.get512 q.1) j = (vlaneAt q.2 j).eval (p.env bs d)

/-- **One segment with known vector registers.** -/
theorem seg_known {Rd Wr : BitVec 64 → Prop} {p : Ph} {bs : List (BitVec 64 × Nat)} {i j : Nat} {m0 : MachineData} {vl vl' : List RegMm} {b : Nat → BitVec 64} {tab tab' : Tab}
    {ks ks' : List (RegMm × List Sym)} {cand : List Loc} (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) (hin : p.In Rd Wr bs)
    (h : PSt p bs k i m0 vl b tab st) (hk : Known p bs ks st.data) (hlit : ks'.all (fun q ↦ q.2.all closedV) = true)
    (hc : segK p i j vl vl' ks ks' cand tab = some tab') {R : MachineState → Prop}
    (cont : ∀ st', PSt p bs k j m0 vl' b tab' st' → Known p bs ks' st'.data → Eventually tr R st') : Eventually tr R st := by
  unfold segK at hc
  split at hc
  · rename_i S j' hw
    split at hc
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h1
      cases hc
      have hm0 : Match (p.env bs st.data) (sK p vl ks) st.data :=
        { h.m with
          vregs := fun r ls hr j hj ↦ by
            rcases vlookup_app hr with ⟨q, hq, e1, e2⟩ | hr
            · subst e1; subst e2
              exact hk q hq j (by simp only [AvxWidth.bits] at hj; omega)
            · exact h.m.vregs r ls hr j hj }
      refine walk_thenR hlift hp hw h.wf ⟨trivial, trivial⟩ (fun r a n hb j hj ↦ (hin r a n hb j hj).1) (fun r a n hb hr j hj ↦ (hin r a n hb j hj).2 hr) h.pc hm0
        ⟨fun st' ⟨hm, _, hpc⟩ ↦ cont st' { h.next hm hpc h1 h2 (live := []) (tab' := []) rfl with tab := fun e he ↦ ?_ } fun q hq j hj ↦ ?_, trivial⟩
      · obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
        obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.1 ht
        exact (h.sym_eq hm h3).trans (nfG_sound (fun g l hl ↦ h.tab _ (mem_lookup hl)) h4)
      · have e := of_decide_eq_true (List.all_eq_true.1 h3 q hq)
        refine (hm.vregs q.1 q.2 e j (by simp only [AvxWidth.bits]; omega)).trans ?_
        refine closedV_eval (env := p.env bs st.data) (env' := p.env bs st'.data) rfl ?_
        have h4 := List.all_eq_true.1 hlit q hq
        unfold vlaneAt
        rw [List.getD_eq_getElem?_getD]
        cases hg : q.2[j]? with
        | none => rfl
        | some v => exact List.all_eq_true.1 h4 v (List.mem_of_getElem? hg)
    · cases hc
  · cases hc

/-- **The message from the two sums.** -/
theorem tail_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) (h : AtS x k 578 st) (htb : TblAt smallTbl x)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {E F Q : BitVec 64} (oE : WObj x E 192) (aE : E.toNat % 32 = 0) (hc : reg st.data .rcx = E)
    (oF : Obj x F 96) (hF : rdF x st.data (fL 760 0) = F) (oQ : WObj x Q 48) (hQ : reg st.data .rbx = Q) (ap : Apart E 192 Q 48)
    {f0 fq : Nat → F192} {kc : F192} (v0 : VecW st.data.dmem E f0) (hq : EqS x st.data fq) (hk : ∀ c < 3, WAt st.data.dmem (off F 72) (8 * c) (limb kc c))
    {uA uB : Nat → F192Unreduced} (sA : SumF x st.data locA uA) (sB : SumF x st.data locB uB) (hi : Hi st.data grpV) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1017)) tailCh tailL (InRange Q 48) st st' →
      (∀ c < 3, WAt st'.data.dmem Q (8 * c) (limb (kc.add (sumU fun l ↦ mulUnreduced ((f0 l).add (uA l).reduce) (fq l)).reduce) c)) →
      (∀ c < 3, WAt st'.data.dmem Q (24 + 8 * c) (limb (sumU fun l ↦ mulUnreduced (uB l).reduce (fq l)).reduce c)) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := h
  have hr : Rgs x tp (bsT x E F Q) := by
    refine ⟨by rw [hf]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; first | exact htb.obj | exact oF) | exact absurd hro (by decide)
    · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; first | exact oE | exact oQ) | exact absurd (by decide) hro
    · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 5 := (List.getElem?_eq_some_iff.1 hb').1
      interval_cases i <;> interval_cases i' <;> first
        | exact absurd rfl hne | exact absurd (by decide) hro | exact absurd (by decide) hro' | (cases hb; cases hb'; first | exact ap | exact ap.symm)
  have hr' : Rgs x fp (bsT x E F Q) := ⟨hr.fr, hr.ro0, hr.ro, hr.own, hr.apart⟩
  have hwf := hr.wf hg hkp
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  let fs : List (Nat → F192) := [f0, fun l ↦ wE false (uA l), fun l ↦ wE true (uA l), fun l ↦ wE false (uB l), fun l ↦ wE true (uB l), fq,
    fun l ↦ (f0 l).add (uA l).reduce, fun l ↦ (uB l).reduce, fun _ ↦ kc]
  have e0 : ∀ l < 8, elOf fs l = f0 l := fun l hl ↦ by have := elOf_at fs 0 hl; rwa [Nat.mul_zero, Nat.zero_add] at this
  have e5 : ∀ l < 8, elOf fs (40 + l) = fq l := fun l hl ↦ elOf_at fs 5 hl
  have e6 : ∀ l < 8, elOf fs (48 + l) = (f0 l).add (uA l).reduce := fun l hl ↦ elOf_at fs 6 hl
  have e7 : ∀ l < 8, elOf fs (56 + l) = (uB l).reduce := fun l hl ↦ elOf_at fs 7 hl
  have e8 : elOf fs 64 = kc := elOf_at fs 8 (l := 0) (by decide)
  have dA : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 8 l c h) = half h (coef (uA l) c) := fun l hl c hc h ↦ den_prodN (a := 1) rfl rfl hl hc h
  have dB : ∀ l < 8, ∀ c < 3, ∀ h, den (limbN (elOf fs)) (prodN 24 l c h) = half h (coef (uB l) c) := fun l hl c hc h ↦ den_prodN (a := 3) rfl rfl hl hc h
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locA l c h) = true := by rw [hf]; decide
  have lB : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locB l c h) = true := by rw [hf]; decide
  have hS : PSt tp (bsT x E F Q) k 578 st.data grpV (limbN (elOf fs)) tailT0 st := by
    refine hr.start hg hkp hpc ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ (fun _ hm ↦ by cases hm) ?_ hi ?_
    · simp only [tp, List.mem_singleton, forall_eq]; rfl
    · simp only [tp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨hsp.trans ?_, hc.trans (BitVec.add_zero _).symm, hQ.trans (BitVec.add_zero _).symm⟩
      show _ = rspOf x.m0 - 1440#64 + 8#64
      bv_omega
    · simp only [tp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl htb.al, align32 rfl aE⟩
    · intro w hw i hi
      rcases List.mem_cons.1 hw with rfl | hw
      · show st.data.dmem.get? ((tp.env (bsT x E F Q) st.data).base 0 + BitVec.ofNat 64 (768 + i)) = some (Sym.byteOf ((tp.env (bsT x E F Q) st.data).base 3 + 0#64) i)
        have b0 : (tp.env (bsT x E F Q) st.data).regions[0]? = some (rspOf x.m0 - 1440#64, 1448) := rfl
        have b3 : (tp.env (bsT x E F Q) st.data).regions[3]? = some (F, 96) := rfl
        rw [Env.base_eq b0, Env.base_eq b3, BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc]
        have hi : i < 8 := hi
        refine get?_of_word (fun j hj ↦ ?_) hi |>.trans (congrArg (fun v ↦ some (Sym.byteOf v i)) ((Ph.at_mem hwf b0 (o := 768) (by decide)).symm.trans ((at_rdF hr hwf (l := .mem 0 768) (by rw [hf]; rfl)).trans hF)))
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hwf.mapped 0 _ 1448 b0 _ (by omega)
      · exact htb.words rfl hR w hw i hi
    · intro e he
      simp only [tailT0, List.mem_append] at he
      rcases he with (((he | he) | he) | he) | he
      · exact vec_tab hwf (r := 2) (n := 192) rfl (by decide) ((o0 E).symm ▸ v0) e0 e he
      · exact sA.tab hr hwf lA dA e he
      · exact sB.tab hr hwf lB dB e he
      · obtain ⟨q, hq', he⟩ := List.mem_flatMap.1 he
        obtain ⟨⟨w, j⟩, hw, rfl⟩ := List.mem_map.1 he
        obtain ⟨hl4, hlt⟩ := eqFr_lt q hq'
        have hj' := List.mem_zipIdx hw
        have hj : j < 4 := by omega
        have hw' : q.2.getD j none = w := by
          rw [List.getD_eq_getElem?_getD]
          have := List.mk_mem_zipIdx_iff_getElem?.1 hw
          rw [this]; rfl
        have ho : ∀ q ∈ eqFr, ∀ j < 4, frOk x.fsz (fL q.1 j) = true := by rw [hf]; decide
        rw [at_rdF hr hwf (ho q hq' j hj), hq q hq' j hj, hw']
        cases w with
        | none => rfl
        | some i =>
          have hi24 := hlt j hj i hw'
          show limb (fq (i / 3)) (i % 3) = den (limbN (elOf fs)) (nmT (3 * 40 + i))
          rw [den_nmT]
          unfold limbN
          rw [show (3 * 40 + i) / 3 = 40 + i / 3 by omega, show (3 * 40 + i) % 3 = i % 3 by omega, e5 _ (by omega)]
      · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 he
        have hc3 := List.mem_range.1 hc'
        have := at_of_wAt (p := tp) (r := 3) (n := 96) hwf rfl (hk c hc3) (by omega)
        rw [this, den_nm _ _ hc3, e8]
  have hD := tailD_ok (fs := fs) (f0 := f0) (uA := uA) (uB := uB) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨t5, h1, hs⟩ := any_some tailChain_ok
  obtain ⟨t4, h1, h5⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t3, h1, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t2, h1, h3⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨r1, h1, n1⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨r2, h2, n2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨r3, h3, n3⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨r4, h4, n4⟩ := Option.bind_eq_some_iff.1 h4
  have hin := hr.inB hg
  have none' : ∀ (p : Ph) (d : MachineData), Known p (bsT x E F Q) [] d := fun _ _ _ hq ↦ by cases hq
  refine seg_known hlift hp hin hS (none' _ _) (by decide) h1 fun st1 s1 k1 ↦ ?_
  refine seg_known hlift hp hin (s1.name hD n1) k1 (by decide) h2 fun st2 s2 k2 ↦ ?_
  refine seg_known hlift hp hin (s2.name hD n2) k2 (by decide) h3 fun st3 s3 k3 ↦ ?_
  refine seg_known hlift hp hin (s3.name hD n3) k3 (by decide) h4 fun st4 s4 k4 ↦ ?_
  refine seg_known hlift hp (hr'.inB hg) (to_fp (s4.name hD n4)) (none' _ _) (by decide) h5 fun st5 s5 _ ↦ ?_
  have hT := (s5.toKept0.same_tab hs).tab
  have hw5 := s5.wf
  have red : ∀ (q : Nat) (G : Nat → F192) (hG : ∀ l < 8, elOf fs (q + l) = G l) (c : Nat), c < 3 → (laneSum q c true).all (fun t ↦ t.1 = 0) = true →
      den (limbN (elOf fs)) (redW (laneSum q c)) = limb (sumU fun l ↦ mulUnreduced (G l) (fq l)).reduce c := fun q G hG c hc hop ↦ by
    have e : (sumU fun l ↦ mulUnreduced (elOf fs (q + l)) (elOf fs (40 + l))) = sumU fun l ↦ mulUnreduced (G l) (fq l) := by
      unfold sumU
      refine List.foldr_ext _ _ _ fun l hl _ ↦ ?_
      show (mulUnreduced (elOf fs (q + l)) (elOf fs (40 + l))).xor _ = _
      rw [hG l (List.mem_range.1 hl), e5 l (List.mem_range.1 hl)]
    rw [den_redW hop, den_laneSum hc, den_laneSum hc, e, ← limb_reduce _ hc]
  have out : ∀ c < 3, (Loc.mem 4 (8 * c), nmT (3 * 64 + c) ++ redW (laneSum 48 c)) ∈ outTab ∧ (Loc.mem 4 (24 + 8 * c), redW (laneSum 56 c)) ∈ outTab := fun c hc ↦
    ⟨List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩⟩
  refine cont st5 (hr'.did hg (to_fp hS) s5 (by decide) (by decide) ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
  · simp only [fp, tp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
    intro _ a n hb u h3 h4
    cases hb
    unfold InRange
    bv_omega
  · have := hT _ (out c hc).1
    rw [den_append, den_nm _ _ hc, e8, red 48 _ e6 c hc (laneSum_op c hc).1, ← limb_add] at this
    have := wAt_of_at (o := 0) (o' := 8 * c) (p := fp) (r := 4) (n := 48) hw5 rfl ((congrArg (fun o ↦ fp.at (bsT x E F Q) st5.data (.mem 4 o)) (Nat.zero_add _)).trans this) (by omega)
    rwa [o0] at this
  · have := hT _ (out c hc).2
    rw [red 56 _ e7 c hc (laneSum_op c hc).2] at this
    have := wAt_of_at (o := 0) (o' := 24 + 8 * c) (p := fp) (r := 4) (n := 48) hw5 rfl ((congrArg (fun o ↦ fp.at (bsT x E F Q) st5.data (.mem 4 o)) (Nat.zero_add _)).trans this) (by omega)
    rwa [o0] at this

end

end ProverAsm.Bus.X64.Table.Small
