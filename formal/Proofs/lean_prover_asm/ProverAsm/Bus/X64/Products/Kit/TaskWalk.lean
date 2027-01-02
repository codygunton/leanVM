module

public import ProverAsm.Bus.X64.Products.Kit.PathRo
public import ProverAsm.Bus.X64.Products.Kit.Site
import ProverAsm.Heavy

/-!
# A walk that sets or clears `IN_TASK`

What a cut keeps (`KeptAt`) says that `IN_TASK` is zero, so a state with the byte set has no such fact. Its *twin* has: the same state with the byte zero (`Twin`). `task_walk`: a walk whose region `1` is that byte, from a state whose twin
is kept; the end's twin is kept. `setsByte` checks that each path stores the value `v` there.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText

@[expose] public section

/-- **`m` is the state `a` with the byte at `it` zero.** -/
structure Twin (it : BitVec 64) (a m : MachineData) : Prop where
  rsp : rspOf m = rspOf a
  df : m.df = a.df
  regs : ∀ r, reg m r = reg a r
  same : ∀ q, q ≠ it → m.dmem.get? q = a.dmem.get? q
  zero : m.dmem.get? it = some 0

/-- Each path stores the value `v` to the byte of region `1`. -/
def setsByte (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (A : Cut2) (v : Nat) : Bool :=
  match run code jt cuts A.i A.S with
  | some lv => lv.all fun lf ↦ findWrite 1 0 lf.S.mem == some (.lit v, 0)
  | none => false

/-- The state with the byte zero. -/
def zeroTwin (it : BitVec 64) (a : MachineData) : MachineData := { a with dmem := a.dmem.insert it 0 }

end

public section

theorem zeroTwin_twin (it : BitVec 64) (a : MachineData) : Twin it a (zeroTwin it a) where
  rsp := rfl
  df := rfl
  regs _ := rfl
  same q hq := by
    show (a.dmem.insert it 0)[q]? = a.dmem[q]?
    rw [Std.ExtHashMap.getElem?_insert]
    exact ite_eq_right fun h ↦ hq (eq_of_beq h).symm
  zero := by
    show (a.dmem.insert it 0)[it]? = _
    rw [Std.ExtHashMap.getElem?_insert, ite_eq_left (by simp)]

/-- The store between the twins. -/
theorem Twin.step {it : BitVec 64} {a m : MachineData} (h : Twin it a m) (h1 : (a.dmem.get? it).isSome) : TaskStep it m a ∧ TaskStep it a m :=
  ⟨⟨fun q hq ↦ (h.same q hq).symm, fun q hq ↦ by by_cases e : q = it; exacts [e ▸ h1, by rwa [← h.same q e]]⟩,
    ⟨fun q hq ↦ h.same q hq, fun q hq ↦ by by_cases e : q = it; exacts [by rw [e, h.zero]; rfl, by rwa [h.same q e]]⟩⟩

theorem Twin.word {it : BitVec 64} {a m : MachineData} (h : Twin it a m) : WordAt m.dmem it 1 0 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.zero]
    rfl

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {rs : List (BitVec 64 × Nat)}

/-- **A walk whose region `1` is `IN_TASK`**, from the state `st` with the twin `m`. -/
theorem task_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m) (tw : Twin (tb + addrOf inTaskDtpoffLabel) st.data m)
    (h1 : (st.data.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true) {v : Nat}
    (hz : setsByte code jt cuts A v = true) (hwr : (ws.all fun w ↦ w.dead || decide (w.wrR = [(1, 0, 1)])) = true) (hA : A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [])
    (hrs : A.regions g = frameReg m0 :: (tb + addrOf inTaskDtpoffLabel, 1) :: rs) (hr : ∀ r ∈ rs, Seen S m0 m.dmem r ∧ ¬ InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel)) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data)) (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun w ↦ ∀ st', (∀ s, w.stop = some s → s.Ok (A.envAt k g st.data) k st') → AllOf (fun c ↦ c.1.eval (A.envAt k g st.data) = c.2) w.conds → Reaches s0 st' →
      (w.dead = false → AllOf (fun p ↦ reg st'.data p.1 = p.2.eval (A.envAt k g st.data)) w.regs ∧ AllOf (fun x ↦ WordAt st'.data.dmem (gf m0 x.1) 8 (x.2.eval (A.envAt k g st.data)).toNat) w.words ∧
        st'.data.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some (Sym.byteOf (BitVec.ofNat 64 v) 0) ∧
        ∀ m', Twin (tb + addrOf inTaskDtpoffLabel) st'.data m' → KeptAt rt S σ T pool wp tb cell sc (if w.call then depth m0 + 8 else depth m0) blocks W m0 σ' lines' own m' ∧ FrSame m0 w.wr m.dmem m'.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) → Eventually (step1 Host.exe) R st') ws) : Eventually (step1 Host.exe) R st := by
  have sT := task_seen H h
  have hsame : ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (tw.same q hq).symm
  have map : ∀ q, (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := (tw.step h1).1.kept
  have hps : ((tb + addrOf inTaskDtpoffLabel, 1) :: rs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_cons.mpr ⟨fun r hr' ↦ Fragment.apart_of_disjoint sT.pos (hr r hr').1.pos sT.noWrap (hr r hr').1.noWrap fun q hq hq' ↦ by
    have e : q = tb + addrOf inTaskDtpoffLabel := by
      have hq : (q - (tb + addrOf inTaskDtpoffLabel)).toNat < 1 := hq
      have : q - (tb + addrOf inTaskDtpoffLabel) = 0 := BitVec.eq_of_toNat_eq (by rw [Nat.lt_one_iff.mp hq]; rfl)
      rw [← BitVec.sub_add_cancel q (tb + addrOf inTaskDtpoffLabel), this]
      exact BitVec.zero_add _
    exact (hr r hr').2 (e ▸ hq'), hp⟩
  have hwf : (A.envAt k g st.data).WFRo := by
    refine wf_of (fun r hr' ↦ ?_) ?_
    · rw [hrs] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨fun i hi ↦ map _ (frameReg_map H h i hi), frameReg_wrap H⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨fun i hi ↦ map _ (sT.map i hi), sT.noWrap⟩
      · exact ⟨fun i hi ↦ map _ ((hr r hr').1.map i hi), (hr r hr').1.noWrap⟩
    · rw [hrs]
      refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, hps⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      exacts [frameReg_apart H sT, frameReg_apart H (hr r hr').1]
  unfold walkOk at hw
  rw [Bool.and_eq_true] at hw
  obtain ⟨hw, hfit⟩ := hw
  unfold setsByte at hz
  cases hlv : run code jt cuts A.i A.S with
  | none => rw [hlv] at hw; cases hw
  | some lv =>
  rw [hlv] at hw hz
  have hw := List.all_eq_true.mp hw
  have hz := List.all_eq_true.mp hz
  refine walk_step hpl hlv hpc hwf (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab (by rw [hA.1]; exact fun _ h ↦ nomatch h) (by rw [hA.2.1]; exact fun _ h ↦ nomatch h) (by rw [hA.2.2]; exact fun _ h ↦ nomatch h))
    (allOf_of_forall fun lf hlf ↦ ?_) hs (allOf_of_forall fun lf hlf st' hl hs' ↦ ?_)
  · have := hwords w hw i hi
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · have := (Bool.and_eq_true _ _ ▸ hw lf hlf).1
    revert this
    cases lf.stop <;> intro this
    all_goals first | trivial | (show (Host.addrOf (k + A.ret)).toBitVec = _; rw [← of_decide_eq_true this])
  obtain ⟨w, hwm, hok⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ ▸ hw lf hlf).2
  have hf := List.all_eq_true.mp hfit w hwm
  simp only [Want.fits, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at hf
  simp only [Want.ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at hok
  obtain ⟨⟨k1, k2⟩, k3⟩ := hok
  refine mem_of_allOf cont hwm st' (fun s hs ↦ ?_) (allOf_of_forall fun c hc ↦ mem_of_allOf hl.2.1 (k2 c hc)) hs' fun hd ↦ ?_
  · rw [hs] at k1
    rw [← of_decide_eq_true k1]
    exact hl.2.2
  obtain ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, -⟩ := k3.resolve_left (by rw [hd]; exact Bool.false_ne_true)
  have hwr := List.all_eq_true.mp hwr w hwm
  rw [hd, Bool.false_or, decide_eq_true_iff] at hwr
  have hb : (A.regions g)[0]? = some (frameReg m0) := by rw [hrs]; rfl
  have hb1 : (A.regions g)[1]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by rw [hrs]; rfl
  refine ⟨allOf_of_forall fun p hp' ↦ hl.1.regs _ _ (h5 p hp'), allOf_of_forall fun x hx ↦ ?_, ?_, fun m' tw' ↦ ?_⟩
  · have := leaf_word hl.1 (h7 x hx) hb
    rw [← H.slot]
    exact this
  · have := hl.1.mem 1 _ 1 hb1 0 Nat.one_pos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [this, memByte, eq_of_beq (hz lf hlf)]
    rfl
  -- The twin.
  have h1' := H.rsp
  have h2' := H.base_nat
  have h3' := H.room
  have h4' := H.depth
  have hso := hl.1.sameOutside_within hwf h6
  have hk := hl.1.kept_ro hwf
  let f' := if w.call then depth m0 + 8 else depth m0
  have hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f' := by
    have e0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (w.sp : Int) := hl.1.regs .rsp _ h4
    have e1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb]
      rfl
    have e2 : w.sp + f' = depth m0 + 8 := by unfold Want.sp; show _ + (if w.call then _ else _) = _; split <;> omega
    rw [tw'.rsp, e0, e1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h2']; omega), h2', H.sub (by omega)]
    omega
  -- What changes is in the frame.
  have hs2 : SameOutside m.dmem m'.dmem fun q ↦ ∃ r ∈ (if w.call then [(0, 8)] else []) ++ w.wr.map fun p ↦ (p.1 + 8, p.2 + 8), (frameBase m0).toNat + r.1 ≤ q.toNat ∧ q.toNat < (frameBase m0).toNat + r.2 := fun q hq ↦ by
    by_cases e : q = tb + addrOf inTaskDtpoffLabel
    · rw [e, tw'.zero, tw.zero]
    rw [tw'.same q e, ← hsame q e]
    refine hso q fun ⟨p, hp', b, n, hb', a1, a2⟩ ↦ hq ?_
    rcases List.mem_append.mp hp' with hp' | hp'
    · rcases List.mem_append.mp hp' with hp' | hp'
      · split at hp'
        · rename_i hc
          rw [List.mem_singleton.mp hp'] at hb' a1 a2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb ▸ hb'))
          exact ⟨(0, 8), List.mem_append_left _ (by rw [ite_eq_left hc]; exact List.mem_singleton_self _), a1, a2⟩
        · cases hp'
      · obtain ⟨p', hp2, rfl⟩ := List.mem_map.mp hp'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb ▸ hb'))
        exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨p', hp2, rfl⟩), a1, a2⟩
    · rw [hwr, List.mem_singleton] at hp'
      subst hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb1 ▸ hb'))
      exact absurd (BitVec.eq_of_toNat_eq (by simp only at a1 a2; omega)) e
  have inF : ∀ {q : BitVec 64} {r : Nat × Nat}, r ∈ (if w.call then [(0, 8)] else []) ++ w.wr.map (fun p ↦ (p.1 + 8, p.2 + 8)) → q.toNat < (frameBase m0).toNat + r.2 → q.toNat < (frameBase m0).toNat + 3080 := fun {q r} hr' hq ↦ by
    rcases List.mem_append.mp hr' with hr' | hr'
    · split at hr'
      · rw [List.mem_singleton.mp hr'] at hq; simp only at hq; omega
      · cases hr'
    · obtain ⟨p', hp2, rfl⟩ := List.mem_map.mp hr'
      have := hf.1 p' hp2
      simp only at hq
      omega
  refine ⟨h.walk H (by omega) hsp (tw'.df.trans (hl.1.df.trans tw.df.symm)) (fun q hq ↦ ?_) hs2 fun q ⟨r, hr', a1, a2⟩ ↦ .inl ⟨H.stk.mpr (by have := inF hr' a2; omega), fun hx ↦ ?_⟩, fun i hi hq ↦ hs2 _ fun ⟨r, hr', a1, a2⟩ ↦ ?_,
    fun q hq ↦ hs2 q fun ⟨r, hr', a1, a2⟩ ↦ hq (H.stkR.mpr (by have := inF hr' a2; omega))⟩
  · by_cases e : q = tb + addrOf inTaskDtpoffLabel
    · rw [e, tw'.zero]; rfl
    · rw [tw'.same q e]
      exact hk q (map q hq)
  · have := (H.pushes (by omega)).mp hx
    have := inF hr' a2
    omega
  · have hn := H.gf_nat (o := i) (by omega)
    rcases List.mem_append.mp hr' with hr' | hr'
    · split at hr'
      · rw [List.mem_singleton.mp hr'] at a1 a2; simp only at a1 a2; omega
      · cases hr'
    · obtain ⟨p', hp2, rfl⟩ := List.mem_map.mp hr'
      have := hq p' hp2
      simp only at a1 a2
      omega

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.task_walk
