module

public import ProverAsm.Layout.X64.Build.Back.BcFacts
public import ProverAsm.Layout.X64.Build.Back.EndRun

/-!
# The bytecode counters (D5) (x86-64): the set-up

- `choose_step` (2382 to 2421), `count_step` (to 2447), `part_step` (to the publication, the inline loop or the end).
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The tasks: `⌈n / w⌉`. -/
def nTsk (n w : Nat) : Nat := (n + w - 1) / w

end

public section

/-! ## The values -/

theorem self64 (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem mod64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem nTsk_lt {n w t : Nat} (hw : 0 < w) (ht : t < nTsk n w) : w * t < n := by
  unfold nTsk at ht
  have h1 := Nat.mul_le_of_le_div w (t + 1) _ (Nat.succ_le_of_lt ht)
  rw [Nat.mul_comm, Nat.mul_succ] at h1
  omega

theorem nTsk_last {n w t : Nat} (hw : 0 < w) (ht : t + 1 = nTsk n w) : n ≤ w * (t + 1) := by
  have h1 := Nat.lt_div_mul_add hw (a := n + w - 1)
  unfold nTsk at ht
  rw [← ht, Nat.mul_comm] at h1
  omega

theorem nTsk_next {n w t : Nat} (hw : 0 < w) (ht : t + 1 < nTsk n w) : w * (t + 1) < n := nTsk_lt hw ht

section
variable [Kraken.Labels] {E : Env}

theorem chunk_eval {n : Nat} (hl : lenL.eval E = BitVec.ofNat 64 n) (hn : n ≤ 2 ^ 60) :
    ∃ w, chunkS.eval E = BitVec.ofNat 64 w ∧ 0 < w ∧ w ≤ max 1 n := by
  have hs : 64 ≤ (shareS.eval E).toNat := by
    show 64 ≤ (if (!CmpOp.apply .ult .W64 (ceilS.eval E) (BitVec.ofNat 64 65)) = true then ceilS.eval E else
        BitVec.ofNat 64 64).toNat
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits]
    split
    · rename_i h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    · exact Nat.le_refl _
  have hL : (len1S.eval E).toNat = max 1 n := by
    show (BinOp.apply .add .W64 (lenL.eval E) (if CmpOp.apply .ult .W64 (lenL.eval E) (BitVec.ofNat 64 1) = true then
        BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)).toNat = _
    rw [hl]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, mod64 (show n < 2 ^ 64 by omega),
        mod64 (show 1 < 2 ^ 64 by decide)]
    split
    · rename_i h
      have h := of_decide_eq_true h
      rw [BitVec.toNat_add, mod64 (show n < 2 ^ 64 by omega), mod64 (show 1 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by
          omega)]
      omega
    · rename_i h
      have h := of_decide_eq_false (Bool.not_eq_true _ ▸ h)
      rw [BitVec.toNat_add, mod64 (show n < 2 ^ 64 by omega), mod64 (show 0 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by
          omega)]
      omega
  refine ⟨(chunkS.eval E).toNat, self64 _, ?_⟩
  have hc : chunkS.eval E = if (!CmpOp.apply .ult .W64 (len1S.eval E) (shareS.eval E)) = true then shareS.eval E else
      len1S.eval E := rfl
  rw [hc]
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  split
  · rename_i h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · omega

theorem sum_eval {n w : Nat} (h1 : E.vars 275 = BitVec.ofNat 64 n) (h2 : E.vars 276 = BitVec.ofNat 64 w) (h0 : 0 < w)
    (hn : n + w < 2 ^ 64) :
    sumS.eval E = BitVec.ofNat 64 (n + w - 1) := by
  show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (E.vars 275) (E.vars 276)) (BitVec.ofNat 64 1) = _
  rw [h1, h2]
  change BitVec.ofNat 64 n + BitVec.ofNat 64 w - BitVec.ofNat 64 1 = _
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, BitVec.toNat_sub, mod64 hn, mod64 (show 1 < 2 ^ 64 by decide),
      mod64 (show n + w - 1 < 2 ^ 64 by omega)]
  omega

theorem ult_eval {x y : Sym} {m n : Nat} (hx : x.eval E = BitVec.ofNat 64 m) (hy : y.eval E = BitVec.ofNat 64 n)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 x y).eval E = decide (m < n) := by
  show CmpOp.apply .ult .W64 (x.eval E) (y.eval E) = _
  rw [hx, hy]
  simp only [CmpOp.apply, low_W64, BitVec.ult, mod64 hm, mod64 hn]

theorem eq_eval {x y : Sym} {m n : Nat} (hx : x.eval E = BitVec.ofNat 64 m) (hy : y.eval E = BitVec.ofNat 64 n)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 x y).eval E = decide (m = n) := by
  show CmpOp.apply .eq .W64 (x.eval E) (y.eval E) = _
  rw [hx, hy, size_eq hn hm]

theorem or_eval (x y : SBool) : (SBool.or x y).eval E = (x.eval E || y.eval E) := rfl
theorem not_eval (x : SBool) : (SBool.not x).eval E = !x.eval E := rfl

/-- `⌈n / w⌉` from the `div`. -/
theorem ceil_eval {n w : Nat} (h0 : 0 < w) (hn : n + w < 2 ^ 64) (hq : E.vars 278 = BitVec.ofNat 64 (n / w))
    (hr : E.vars 279 = BitVec.ofNat 64 (n % w)) :
    ceilS.eval E = BitVec.ofNat 64 (nTsk n w) := by
  have e1 : nTsk n w = n / w + (if n % w = 0 then 0 else 1) := by
    have h1 := Nat.div_add_mod n w
    have h2 := Nat.mod_lt n h0
    unfold nTsk
    split
    · rename_i hz
      rw [show n + w - 1 = (w - 1) + w * (n / w) by omega, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt (by omega)]
      omega
    · rename_i hz
      rw [show n + w - 1 = (n % w - 1) + w * (n / w + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_div_left _ _ h0,
          Nat.div_eq_of_lt (by omega)]
      omega
  have h1 : n / w ≤ n := Nat.div_le_self _ _
  have h2 : n % w < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt n h0) (by omega)
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.vars 278) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.apply .ult .W64 (E.vars 279) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hq, hr, e1]
  have e3 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) = decide (n % w < 1) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, mod64 h2, mod64 (show 1 < 2 ^ 64 by decide)]
  rw [e3]
  by_cases hz : n % w = 0
  · rw [ite_eq_left hz, hz]
    change BitVec.ofNat 64 (n / w) - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n / w)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right hz, decide_eq_false (show ¬ n % w < 1 by omega)]
    change BitVec.ofNat 64 (n / w) - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 0 = BitVec.ofNat 64
        (n / w + 1)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

end

/-! ## A leaf of D5 -/

theorem tgt5_plain {i : Nat} {t : Tgt} (h : tgt5 i = some t) : stopSites.contains i = false ∧ t.e.call = none := by
  unfold tgt5 at h
  split at h <;> cases h <;> exact ⟨by decide, rfl⟩

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {m w : Nat}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState} {lim : List (Nat × Nat × Nat)}
      {lf : Leaf} {R : MachineState → Prop}
    {stp : Bool}

/-- **A leaf of a walk of D5**: a stop, or what its check says (`X`), with the edge to any target there. -/
theorem leaf5 (hp : Placed code cd) (hA : AtT cd m0 A P g st) (h0 : A.rs[0]? = some (17, 2888 + 8))
    (hlf : LeafIs A lim stp tgt5 lf)
    (hl : lf.Holds (A.envAt cd g st.data) cd st') {X : Prop} (hc : isStop lf = true ∨ X) (hR : ∀ s, AtStop s → R s)
    (k1 : X → (∀ t : Tgt, tgt5 t.e.B.i = some t → lf.stop = .at t.e.B.i → edgeT A lim t lf.S = true) →
    Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st' := by
  rcases hlf with ⟨i, hs, hi, -, hr⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l, hs, -, ht, hcl, -⟩
  · have hpc := hl.2.2
    rw [hs] at hpc
    exact (stop_leaf hp hA h0 hl.1 hr hi hpc).mono hR
  · rcases hc with hc | hc
    · unfold isStop at hc
      rw [hs] at hc
      have hc : stopSites.contains t.e.B.i = true := hc
      rw [(tgt5_plain ht).1] at hc
      cases hc
    · refine k1 hc fun t' ht' hs' ↦ ?_
      rw [← Stop.at.inj (hs'.symm.trans hs), ht'] at ht
      obtain rfl := Option.some.inj ht
      exact hok
  · rw [(tgt5_plain ht).2] at hcl
    cases hcl

/-- Ghosts that the facts do not read. -/
theorem I5.ghost {d : MachineData} (I : I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g d)
    (he : ∀ j < 264, g' j = g j) :
    I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g' d :=
  ⟨fun j hj ↦ (he j hj).trans (I.old j hj), I.df, I.past, I.same, I.done⟩

/-- **An edge of S5 and D5.** -/
theorem edge5 (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (C : C5 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
      (h4 : A.rs[4]? = some (56, 1))
    (hm : m ≤ lenOf wins 4) {t : Tgt} (hna : t.na = []) (hnb : t.nb = []) (hs : lf.stop = .at t.e.B.i)
    (hok : edgeT A limF t lf.S = true)
    (hrs : t.e.B.rs.length ≤ pB (σB t.e lf.S) [] A t.e.B) (ho : ∀ q ∈ σB t.e lf.S, 264 ≤ q.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st') :
    AtT cd m0 t.e.B (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m)
        (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st' := by
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  have I := hA.p
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := (I.base C).base.2.2.2.1
  exact hA.edge hmt hpc hok (fresh2_none hrs) (fun _ hq ↦ absurd (hna ▸ hq) List.not_mem_nil) (fun _ hq ↦
      absurd (hnb ▸ hq) List.not_mem_nil)
    fun hk hso hdf ↦ I.move h hS8 C hm (fun j hj ↦ gOf_low ho _ hj) hdf hk hso fun q hq ↦
        (inLimF h hA h0 h4 h56 hq).imp_right .inl

/-- The ghosts of a `div`: its quotient and its remainder. -/
theorem set2 (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h1 : ∀ p ∈ A.rs, p.1 ≠ 278 ∧ p.1 ≠ 279) (h2 : stFree (some 278) A.S = true ∧ stFree (some 279) A.S = true)
    (x y : BitVec 64) :
    ∃ g1, AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g1 st ∧ g1 278 = x ∧ g1 279 = y ∧
      ∀ j, j ≠ 278 → j ≠ 279 → g1 j = g j := by
  have I := hA.p
  refine ⟨setG (setG g 278 x) 279 y, At2.update (At2.update hA (by decide) (fun p hp ↦ (h1 p hp).1) h2.1 (fun _ ↦
      Iff.rfl)
    (I.ghost fun j hj ↦ setG_ne (by omega))) (by decide) (fun p hp ↦ (h1 p hp).2) h2.2 (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega)]), ?_, setG_eq, fun j h1 h2 ↦ ?_⟩
  · rw [setG_ne (by decide), setG_eq]
  · rw [setG_ne h2, setG_ne h1]

/-! ## The set-up -/

/-- **The chunk is chosen** (2382 to 2421). -/
theorem choose_step (hp : Placed code cd) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c2382 P g st) (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g st.data wins b l σ ba) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ w g', AtT cd m0 c2421 (I5 rt S σ0 T pool wp cell sc a tb m0 g
        st.data wins b l σ ba 0) g'
      st' ∧
      G5 wins ba w g') st := by
  have hA0 := hA.imp C.start
  have hn := C.small
  -- the window's words
  have hW : UsizeAt st.data.dmem (off (g 173) 72) (lenOf wins 4) ∧ (lenOf wins 4 ≠ 0 → UsizeAt st.data.dmem
      (off (g 173) 64) (colOf ba wins 4).toNat)
    := by
    have hw := C.bufs.wins
    have h4 : 4 < (winsB a wins).size := by rw [hw.1]; decide
    have e : (winsB a wins)[4] = wins.getD 4 Win.empty := by
      rw [← (win_col C.model (c := 4) (by decide)).1, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h4]
      rfl
    have := hw.2 4 h4
    rw [e, (win_col C.model (c := 4) (by decide)).2.1] at this
    exact this
  have hlen : ∀ {g1 : Nat → BitVec 64}, g1 173 = g 173 → lenL.eval (c2382.envAt cd g1 st.data) = BitVec.ofNat 64
      (lenOf wins 4) := fun {g1} e ↦
    ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
      show WordAt st.data.dmem (g1 173 + BitVec.ofNat 64 72) 8 _
      rw [e]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hW.1)
  have hthr : ∀ {g1 : Nat → BitVec 64}, (∀ j, j ≠ 278 → j ≠ 279 → g1 j = g j) → thr32.eval (c2382.envAt cd g1 st.data) =
      BitVec.ofNat 64 (thr32.eval (c2382.envAt cd g st.data)).toNat := fun {g1} e ↦ by
    rw [← self64]
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g1 85) (g1 84)) (BitVec.ofNat 64 5) = _
    rw [e 85 (by decide) (by decide), e 84 (by decide) (by decide)]
    rfl
  obtain ⟨d, hd⟩ : ∃ d, (thr32.eval (c2382.envAt cd g st.data)).toNat = d := ⟨_, rfl⟩
  rw [hd] at hthr
  have hd64 : d < 2 ^ 64 := hd ▸ BitVec.isLt _
  obtain ⟨g1, hA1, q1, q2, e1⟩ := set2 hA0 (by decide) (by decide +kernel) (BitVec.ofNat 64 (lenOf wins 4 / d))
      (BitVec.ofNat 64 (lenOf wins 4 % d))
  refine AtT.divWalk hp hA1 c1_ok div2409 div2404 (hlen (e1 173 (by decide) (by decide))) (hthr e1) (by omega) hd64
      (fun hz hd0 ↦ ?_) q1 q2
    (fun s hs S st' hr hm hpc ↦ (stop_leaf hp hA1 rfl hm hr hs hpc).mono fun _ hx ↦ .inl hx) fun _ _ lf hc hlf st' hl ↦
    ?_
  · have := hz _ rfl
    rw [eq_eval (hthr e1) (n := 0) rfl hd64 (by decide), hd0] at this
    cases this
  · simp only [chkC, Bool.or_eq_true, Bool.and_eq_true] at hc
    refine leaf5 hp hA1 rfl hlf hl hc (fun _ hx ↦ .inl hx) fun ⟨⟨⟨⟨ho, hs⟩, c1⟩, c2⟩, c3⟩ hed ↦ ?_
    have hs := beq_iff_eq.1 hs
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2421 } }) ho (.inl hs) rfl
    have hE := hlen (e1 173 (by decide) (by decide))
    obtain ⟨w, w1, w2, w3⟩ := chunk_eval hE hn
    refine .done _ (.inr ⟨w, _, edge5 h hS8 C hA1 rfl rfl (Nat.zero_le _) (t := { e := { B := c2421 } }) rfl rfl hs
        (hed _ rfl hs) o1
      (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl, ⟨fun h0 ↦ (gOf_some c1).trans ?_, (gOf_some c2).trans hE,
          (gOf_some c3).trans w1, w2, w3⟩⟩)
    refine (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := (colOf ba wins 4).toNat) ?_).trans (self64 _).symm
    show WordAt st.data.dmem (g1 173 + BitVec.ofNat 64 64) 8 _
    rw [e1 173 (by decide) (by decide)]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (hW.2 h0)

omit [Host] in
/-- The window's ghosts where they stay. -/
theorem G5.keep (G : G5 wins ba w g) (h1 : g' 274 = g 274) (h2 : g' 275 = g 275) (h3 : g' 276 = g 276) :
    G5 wins ba w g' :=
  ⟨fun h ↦ h1.trans (G.ptr h), h2.trans G.len, h3.trans G.chunk, G.pos, G.le⟩

/-- **The tasks are counted** (2421 to 2447). -/
theorem count_step (hp : Placed code cd) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 c2421 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (G : G5 wins ba w g) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g', AtT cd m0 c2447 (I5 rt S σ0 T pool wp cell sc a tb m0 g0
        dS wins b l σ ba 0) g' st' ∧
      G5 wins ba w g' ∧ g' 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w)) st := by
  have hn := C.small
  have h0 := G.pos
  have hw := G.le
  obtain ⟨g1, hA1, q1, q2, e1⟩ := set2 hA (by decide) (by decide +kernel) (BitVec.ofNat 64 ((lenOf wins 4 + w - 1) / w))
    (BitVec.ofNat 64 ((lenOf wins 4 + w - 1) % w))
  have G1 : G5 wins ba w g1 := G.keep (e1 _ (by decide) (by decide)) (e1 _ (by decide) (by decide))
      (e1 _ (by decide) (by decide))
  refine AtT.divWalk hp hA1 c2_ok div2445 div2439 (sum_eval G1.len G1.chunk h0 (by omega)) G1.chunk (by omega) (by
      omega) (fun _ ↦ by omega) q1 q2
    (fun s hs S st' hr hm hpc ↦ (stop_leaf hp hA1 rfl hm hr hs hpc).mono fun _ hx ↦ .inl hx) fun s hsm lf hc hlf st'
    hl ↦ ?_
  simp only [chkT, Bool.or_eq_true, Bool.and_eq_true] at hc
  refine leaf5 hp hA1 rfl hlf hl hc (fun _ hx ↦ .inl hx) fun ⟨⟨ho, hs⟩, c1⟩ hed ↦ ?_
  have hs := beq_iff_eq.1 hs
  obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2447 } }) ho (.inl hs) rfl
  refine .done _ (.inr ⟨_, edge5 h hS8 C hA1 rfl rfl (Nat.zero_le _) (t := { e := { B := c2447 } }) rfl rfl hs
      (hed _ rfl hs) o1
    (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl, G1.keep (gOf_low o2 _ (by decide)) (gOf_low o2 _ (by decide))
    (gOf_low o2 _ (by decide)), ?_⟩)
  refine (gOf_some c1).trans ?_
  cases s with
  | false => exact q1
  | true =>
    have hlt := Nat.lt_of_le_of_lt (Nat.div_le_self (lenOf wins 4 + w - 1) w) (hsm rfl).1
    show UnOp.apply .trunc .W32 (g1 278) = _
    rw [q1]
    unfold nTsk
    generalize (lenOf wins 4 + w - 1) / w = x at hlt ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- **The publication's facts** (2468). -/
@[expose] def Pub5 (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
  (tb : BitVec 64)
    (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
    (ba : BufAddrs) (w : Nat) (st : MachineState) : Prop :=
  2 ≤ T ∧ 2 ≤ nTsk (lenOf wins 4) w ∧ ∃ g, AtT cd m0 c2468 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0)
      g st ∧ G5 wins ba w g ∧
    g 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w)

/-- **A task's head** (2693). -/
@[expose] def Head5 (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
  (tb : BitVec 64)
    (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
    (ba : BufAddrs) (w t : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtT cd m0 c2693 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t)) g st ∧ G5 wins ba w g ∧
    g 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w) ∧ t < nTsk (lenOf wins 4) w ∧ g 280 = BitVec.ofNat 64 t ∧
        g 281 = -BitVec.ofNat 64 t ∧
    g 282 = BitVec.ofNat 64 (8 * t)

/-- **The end with all slots written** (2581). -/
@[expose] def End5 (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
  (tb : BitVec 64)
    (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
    (ba : BufAddrs) (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2581J (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (lenOf wins 4)) g st

/-- **To the publication, to the first task, or to the end** (2447). -/
theorem part_step (hp : Placed code cd) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 c2447 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (G : G5 wins ba w g)
    (hN : g 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ Pub5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w
        st' ∨
      (∃ g', Head5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w 0 g' st') ∨ End5 rt S σ0 T pool wp cell sc
          a cd tb m0 g0 dS wins b l σ
        ba st') st := by
  have hn := C.small
  have h0 := G.pos
  have hw := G.le
  have hN1 : nTsk (lenOf wins 4) w ≤ lenOf wins 4 + w - 1 := Nat.div_le_self _ _
  have hsum := sum_eval (E := c2447.envAt cd g st.data) G.len G.chunk h0 (by omega)
  have hsome : someW.eval (c2447.envAt cd g st.data) = decide (0 < lenOf wins 4) := by
    show (_ || _) = _
    rw [ult_eval (E := c2447.envAt cd g st.data) (x := .var 276) (y := sumS) G.chunk hsum (by omega) (by omega),
      eq_eval (E := c2447.envAt cd g st.data) (x := .var 276) (y := sumS) G.chunk hsum (by omega) (by omega),
      ← Bool.decide_or, decide_eq_decide]
    omega
  refine AtT.walk hp hA c3_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkP5, Bool.or_eq_true, Bool.and_eq_true] at hc
  refine leaf5 hp hA rfl hlf hl hc (fun _ hx ↦ .inl hx) fun ⟨ho, hx⟩ hed ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  rcases hx with (⟨⟨hs, c1⟩, c2⟩ | ⟨hs, c1⟩) | ⟨⟨hs, c1⟩, c2⟩ <;> have hs := beq_iff_eq.1 hs
  · obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2468 } }) ho (.inl hs) rfl
    have k : ∀ j < 280, gOf (σB { B := c2468 } lf.S) (c2447.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low o2 _ hj
    have h1 := co c1
    have h2 := D2.one_eval (co c2)
    rw [show fewT.eval (c2447.envAt cd g st.data) = _ from ult_eval (E := c2447.envAt cd g st.data) (x := .var 277)
        (y := .lit 2) hN (n := 2) rfl
      (by omega) (by decide), decide_eq_false_iff_not] at h1
    have ht := (hA.p.base C).counts
    have h2 : 2 ≤ (g 85).toNat + (g 84).toNat := h2
    exact .done _ (.inr (.inl ⟨by omega, by omega, _,
      edge5 h hS8 C hA rfl rfl (Nat.zero_le _) (t := { e := { B := c2468 } }) rfl rfl hs (hed _ rfl hs) o1
      (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl, G.keep (k _ (by decide)) (k _ (by decide)) (k _ (by decide)),
          (k _ (by decide)).trans hN⟩))
  · obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2581J } }) ho (.inl hs) rfl
    have h1 := co c1
    rw [hsome, decide_eq_false_iff_not] at h1
    have hz : lenOf wins 4 = 0 := by omega
    have E := edge5 h hS8 C hA rfl rfl (Nat.zero_le _) (t := { e := { B := c2581J } }) rfl rfl hs (hed _ rfl hs) o1
      (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl
    exact .done _ (.inr (.inr (.inr ⟨_, E.imp (by rw [hz]; exact E.p)⟩)))
  · obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2693 } }) ho (.inl hs) rfl
    have k : ∀ j < 280, gOf (σB { B := c2693 } lf.S) (c2447.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low o2 _ hj
    have h1 := co c1
    rw [hsome, decide_eq_true_eq] at h1
    have c2 := List.all_eq_true.1 c2
    refine .done _ (.inr (.inr (.inl ⟨_, edge5 h hS8 C hA rfl rfl (Nat.zero_le _) (t := { e := { B := c2693 } }) rfl rfl
        hs (hed _ rfl hs) o1
      (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl, G.keep (k _ (by decide)) (k _ (by decide)) (k _ (by decide)),
          (k _ (by decide)).trans hN,
        ?_,
      gOf_some (c2 280 (by decide)), gOf_some (c2 281 (by decide)), gOf_some (c2 282 (by decide))⟩)))
    exact Nat.div_pos (by omega) h0

end

end

#guard_axioms choose_step
#guard_axioms count_step
#guard_axioms part_step

end ProverAsm.Layout.X64.Build.Back
