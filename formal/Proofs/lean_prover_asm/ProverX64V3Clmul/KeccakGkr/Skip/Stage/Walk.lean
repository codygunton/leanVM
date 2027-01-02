module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Chain
import ProverAsm.Heavy

/-!
# A walk of the staging that carries what it does not read (x86-64)

`fastWords` is compiled by well-founded recursion, which the kernel does not reduce. `fastWordsK` is the same by recursion on the first list, and `edgeOkK` is `edgeOk` over it (`edgeOkK_eq`).

`carry_ok`: a walk from the template `N`, which has only the registers and words that the walk reads, to directive `j`. The machine is then at the template `N'` that the leaf holds, **and at all that is carried beside it**: words `W` that no write of the
walk touches, and registers `R` that the walk leaves alone. `W` and `R` are any, so the walk is checked once for all of them.

`AtCut.setV`: the variables from `30000` on are free for the values between two walks of one body; a template whose values have only lower variables (`lowB`) does not see them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- The word `w` against the known words, `f` the check of the words after it. -/
def fastInK (L : Layout) (S : SState) (w : Write) (f : List Write → Bool) : List Write → Bool
  | [] => wordOk L S w && f []
  | k :: ks =>
    if k.r < w.r || (k.r == w.r && k.off < w.off) then fastInK L S w f ks
    else if k == w && w.n == 8 && (firstOverlap w.r w.off 8 S.mem).isNone && wordBasic L w then f ks
    else wordOk L S w && f (k :: ks)

/-- `fastWords`, by recursion on the first list. -/
def fastWordsK (L : Layout) (S : SState) : List Write → List Write → Bool
  | [] => fun _ ↦ true
  | w :: ws => fastInK L S w (fastWordsK L S ws)

/-- `wordsOk`. -/
def wordsOkK (L : Layout) (S : SState) (ws : List Write) : Bool :=
  if sortedB S.known then fastWordsK L S ws S.known else ws.all (wordOk L S)

/-- `edgeOk`. -/
def edgeOkK (L : Layout) (S : SState) (B : CutT) : Bool :=
  L.basesOk B && B.regs.all (regOk S) && wordsOkK L S B.words && B.vregs.all (vregOk S)

/-- A closed value whose variables are below `30000`. -/
def lowB : Sym → Bool
  | .lit _ | .ptr _ _ | .label _ => true
  | .var i => decide (i < 30000)
  | .bin _ _ a b => lowB a && lowB b
  | .un _ _ a => lowB a
  | .tern _ _ a b c => lowB a && lowB b && lowB c
  | _ => false

/-- The write is inside one of the ranges `wr` (region, offset, bytes). -/
def inWr (wr : List (Nat × Nat × Nat)) (w : Write) : Bool := wr.any fun t ↦ t.1 == w.r && decide (t.2.1 ≤ w.off) && decide (w.off + w.n ≤ t.2.1 + t.2.2)

/-- A word that a walk with writes in `wr` carries: its value is closed, it is inside its region, and it is apart from the ranges. -/
def carryB (wr : List (Nat × Nat × Nat)) (w : Write) : Bool :=
  closedB w.v && (slay.regions[w.r]?.any fun p ↦ decide (w.off + w.n ≤ p.2)) && wr.all fun t ↦ t.1 != w.r || decide (w.off + w.n ≤ t.2.1) || decide (t.2.1 + t.2.2 ≤ w.off)

/-- **The check of one walk** from `N` at `i` to `N'` at `j`: its writes are in `wr`, the registers `keep` are left alone, and `P` holds at the leaf. -/
def walkB (jt : List (Nat × Nat)) (cuts : List Nat) (N : CutT) (i : Nat) (N' : CutT) (j : Nat) (wr : List (Nat × Nat × Nat)) (keep : List Reg64) (P : SState → Bool) : Bool :=
  match run code jt cuts i (slay.S N) with
  | some [lf] => lf.stop == .at j && (edgeOkK slay lf.S N' && (leafOk slay lf.S && (lf.S.mem.all (inWr wr) && (keep.all (fun r ↦ lf.S.reg r == some (.reg r)) && P lf.S))))
  | _ => false

end

public section

theorem fastInK_eq {L : Layout} {S : SState} {w : Write} {ws : List Write} {f : List Write → Bool} (hf : ∀ ks, f ks = fastWords L S ws ks) :
    ∀ ks, fastInK L S w f ks = fastWords L S (w :: ws) ks
  | [] => by rw [fastInK, fastWords, hf]
  | k :: ks => by rw [fastInK, fastWords, hf, hf, fastInK_eq hf ks]

/-- **`fastWordsK` is `fastWords`.** -/
theorem fastWordsK_eq {L : Layout} {S : SState} : ∀ ws ks : List Write, fastWordsK L S ws ks = fastWords L S ws ks
  | [], ks => by simp [fastWordsK, fastWords]
  | _ :: ws, ks => fastInK_eq (fastWordsK_eq ws) ks

theorem edgeOkK_eq (L : Layout) (S : SState) (B : CutT) : edgeOkK L S B = edgeOk L S B := by
  simp only [edgeOkK, edgeOk, wordsOkK, wordsOk, fastWordsK_eq]

theorem lowB_closed : ∀ s : Sym, lowB s = true → closedB s = true
  | .lit _, _ | .ptr _ _, _ | .label _, _ | .var _, _ => rfl
  | .bin _ _ a b, h => by
    simp only [lowB, Bool.and_eq_true] at h
    simp only [closedB, lowB_closed a h.1, lowB_closed b h.2, Bool.and_self]
  | .un _ _ a, h => by
    simp only [lowB] at h
    simp only [closedB, lowB_closed a h]
  | .tern _ _ a b c, h => by
    simp only [lowB, Bool.and_eq_true] at h
    simp only [closedB, lowB_closed a h.1.1, lowB_closed b h.1.2, lowB_closed c h.2, Bool.and_self]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .ite _ _ _, h => by simp [lowB] at h

/-- A value with low variables does not see the others. -/
theorem eval_low [Kraken.Labels] {e1 e2 : Env} (hv : ∀ i < 30000, e1.vars i = e2.vars i) (hr : e1.regions = e2.regions) :
    ∀ s : Sym, lowB s = true → s.eval e1 = s.eval e2
  | .lit _, _ => rfl
  | .var i, h => by
    simp only [lowB, decide_eq_true_eq] at h
    simp only [Sym.eval, hv i h]
  | .ptr _ _, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    simp only [lowB, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_low hv hr a h.1, eval_low hv hr b h.2]
  | .un _ _ a, h => by
    simp only [lowB] at h
    simp only [Sym.eval, eval_low hv hr a h]
  | .tern _ _ a b c, h => by
    simp only [lowB, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_low hv hr a h.1.1, eval_low hv hr b h.1.2, eval_low hv hr c h.2]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .ite _ _ _, h => by simp [lowB] at h

section
variable [Kraken.Labels] {V V' : Nat → BitVec 64} {m : MachineData} {T T' : CutT}

/-- A template with fewer registers, words and vector registers. -/
theorem AtCut.sub (h : AtCut slay T V m) (hr : ∀ p ∈ T'.regs, m.regs.get64 p.1 = p.2.eval (slay.env m V)) (hw : ∀ w ∈ T'.words, w ∈ T.words)
    (hv : ∀ p ∈ T'.vregs, VecOk (slay.env m V) p.2 (m.zmms.get512 p.1)) : AtCut slay T' V m :=
  AtCut.of h.1 hr (fun _ hm _ hi ↦ h.word (hw _ hm) hi) hv fun _ hq ↦ h.align hq

theorem slay_at_low (hag : ∀ i < 30000, V' i = V i) : slay.at m V' = slay.at m V := by
  unfold Layout.at
  refine List.map_congr_left fun p hp ↦ ?_
  have hlow : slay.regions.all (fun p ↦ match p.1 with | .var i => decide (i < 30000) | _ => true) = true := by decide +kernel
  have h := List.all_eq_true.mp hlow p hp
  obtain ⟨b, n⟩ := p
  cases b with
  | reg r => rfl
  | label l => rfl
  | var i => exact congrArg (·, n) (hag i (by simpa using h))

/-- **Other values for the high variables**: the same regions. -/
theorem RgIn.setV {Rd Wr : BitVec 64 → Prop} (h : RgIn Rd Wr slay V m) (hag : ∀ i < 30000, V' i = V i) : RgIn Rd Wr slay V' m := by
  unfold RgIn
  rw [slay_at_low hag]
  exact h

/-- **Other values for the high variables**, and other vector registers. -/
theorem AtCut.setV (h : AtCut slay T V m) (hag : ∀ i < 30000, V' i = V i) (hr : ∀ p ∈ T.regs, lowB p.2 = true) (hw : ∀ w ∈ T.words, lowB w.v = true) {vr : List (RegMm × List Sym)}
    (hv : ∀ p ∈ vr, VecOk (slay.env m V') p.2 (m.zmms.get512 p.1)) (hreg : ∀ p ∈ T.regs, m.regs.get64 p.1 = p.2.eval (slay.env m V)) : AtCut slay ⟨T.regs, T.words, vr⟩ V' m := by
  have hat : (slay.env m V').regions = (slay.env m V).regions := slay_at_low hag
  have he : ∀ s, lowB s = true → s.eval (slay.env m V') = s.eval (slay.env m V) := eval_low hag hat
  have hbase : ∀ r, (slay.env m V').base r = (slay.env m V).base r := fun r ↦ by simp only [Env.base, hat]
  refine AtCut.of
    { noWrap := fun r b n h' ↦ h.1.noWrap r b n (hat ▸ h')
      mapped := fun r b n h' i hi ↦ h.1.mapped r b n (hat ▸ h') i hi
      disjointOf := fun r r' b b' n n' hro hne h1 h2 ↦ h.1.disjointOf r r' b b' n n' hro hne (hat ▸ h1) (hat ▸ h2) }
    (fun p hp ↦ ?_) (fun w hwm i hi ↦ ?_) hv (fun q hq ↦ ?_)
  · rw [he _ (hr p hp)]
    exact hreg p hp
  · rw [hbase, he _ (hw w hwm)]
    exact h.word hwm hi
  · rw [he _ (by simp [alignFact, lowB])]
    exact h.align hq

end

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {mA mB : MachineData} {S : SState} {wr : List (Nat × Nat × Nat)}

/-- **A carried word is kept** by a walk whose writes are in `wr`. -/
theorem carry_byte (hwf : (slay.env mA V).WFRo) (hm : Match (slay.env mA V) S mB) (hleaf : leafOk slay S = true) (hcov : S.mem.all (inWr wr) = true) {w : Write}
    (hc : carryB wr w = true) {i : Nat} (hi : i < w.n) :
    mB.dmem.get? ((slay.env mA V).base w.r + BitVec.ofNat 64 (w.off + i)) = mA.dmem.get? ((slay.env mA V).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  simp only [carryB, Bool.and_eq_true] at hc
  obtain ⟨⟨-, hreg⟩, hap⟩ := hc
  cases hrw : slay.regions[w.r]? with
  | none => simp [hrw] at hreg
  | some p =>
  obtain ⟨bs, sz⟩ := p
  simp only [hrw, Option.any_some, decide_eq_true_eq] at hreg
  have hR : (slay.env mA V).regions[w.r]? = some (bs.addr mA V, sz) := by
    simp only [Layout.env_regions, Layout.at, List.getElem?_map, hrw, Option.map_some]
  rw [Env.base_eq hR]
  refine hm.get?_mem0_ro hwf ?_
  rintro ⟨u, hu, b', sz', hR', h1, h2⟩
  obtain ⟨hro, b'', sz'', hR'', hle⟩ := leafOk_mem (m := mA) (V := V) hleaf u hu
  rw [hR'] at hR''
  cases hR''
  have hnb := hwf.noWrap w.r _ sz hR
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  by_cases e : u.r = w.r
  · rw [e, hR] at hR'
    cases hR'
    obtain ⟨t, ht, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov u hu)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have h' := List.all_eq_true.mp hap t ht
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h'
    omega
  · have hd := hwf.disjointOf u.r w.r b' _ sz' sz hro e hR' hR
    omega

/-- **A walk with what it carries.** -/
theorem carry_ok {k : Nat} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {N N' : CutT} {i j : Nat} {keep : List Reg64} {P : SState → Bool} (h : walkB jt cuts N i N' j wr keep P = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hA : AtCut slay N V st.data) (hC : RgIn C.Rd C.Wr slay V st.data) {W : List Write} (hW : ∀ w ∈ W, carryB wr w = true ∧ ∀ i < w.n,
      st.data.dmem.get? ((slay.env st.data V).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (slay.env st.data V)) i))
    {R : List (Reg64 × Sym)} (hR : ∀ p ∈ R, p.1 ∈ keep ∧ closedB p.2 = true ∧ st.data.regs.get64 p.1 = p.2.eval (slay.env st.data V)) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧ (∃ lf, run code jt cuts i (slay.S N) = some [lf] ∧ P lf.S = true ∧ Match (slay.env st.data V) lf.S st'.data) ∧
      AtCut slay ⟨N'.regs ++ R, N'.words ++ W, []⟩ V st'.data ∧ Keeps slay V st.data st'.data) st := by
  unfold walkB at h
  split at h
  · rename_i lf hrun
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hstop, hedge, hleaf, hcov, hkeep, hP⟩ := h
    rw [edgeOkK_eq] at hedge
    refine (walk_leaf hp hrun hstop hpc hA hC).monoR fun st' ⟨hpc', hm⟩ ↦ ?_
    have hk := leaf_keeps hA hm hedge hleaf
    have hE := hA.edge hm hedge
    have hat : slay.at st'.data V = slay.at st.data V := hk.1
    have hbase : ∀ r, (slay.env st'.data V).base r = (slay.env st.data V).base r := fun r ↦ by simp only [Env.base, Layout.env_regions, hat]
    refine ⟨hpc', ⟨lf, hrun, hP, hm⟩, AtCut.of hE.1 (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ absurd hp List.not_mem_nil) fun q hq ↦ hE.align hq, hk⟩
    · rcases List.mem_append.mp hp with hp | hp
      · have hok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hedge).1).1).2 p hp
        simp only [regOk, Bool.and_eq_true, beq_iff_eq] at hok
        rw [hm.regs _ _ hok.2]
        exact (eval_closed_at hat hok.1).symm
      · obtain ⟨h1, h2, h3⟩ := hR p hp
        have h4 := List.all_eq_true.mp hkeep _ h1
        rw [beq_iff_eq] at h4
        rw [hm.regs _ _ h4, eval_closed_at hat h2, ← h3]
        rfl
    · rcases List.mem_append.mp hw with hw | hw
      · exact hE.word hw hi
      · obtain ⟨h1, h2⟩ := hW w hw
        have hc : closedB w.v = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).1).1
        rw [hbase, eval_closed_at hat hc, carry_byte hA.1 hm hleaf hcov h1 hi]
        exact h2 i hi
  · cases h

end

end

#guard_axioms AtCut.setV
#guard_axioms carry_ok

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
