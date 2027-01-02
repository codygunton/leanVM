module

public import ProverX64V3Clmul.Whir.SumStrips.Heap

/-!
# The sparse transform's second pass: from a cut to the allocator's next return

- `mallocGo`, `freeGo`: a walk to a call of `malloc` or of `free`, then the rest of the claim, from the call's return.
- `stopA`, `stopB`: from a return of `malloc` with a null pointer the claim runs to `handle_error`. `zeroStart`: with a buffer, it goes to the zero loops.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult add64 sub64 mul64 and64 ev_ptr)
open ProverX64V3Clmul.Whir.RunReplica (reg_sub noOwn at_of)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

section
variable [Host]

/-- The bytes of a buffer. -/
theorem bytes_eval {env : Env} {n : Nat} (h : nS.eval env = BitVec.ofNat 64 n) : bytesS.eval env = BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (nS.eval env) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (nS.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h, mul64, mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; omega

/-- A test of a value against zero. -/
theorem null_eval {env : Env} {s : Sym} : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval env = decide (s.eval env = 0) := by
  rw [ev_eq]
  show decide (BinOp.apply .and .W64 (s.eval env) (s.eval env) = BitVec.ofNat 64 0) = _
  rw [and64, BitVec.and_self]; rfl

theorem gC_ne {res : List (Reg64 × Nat)} {env : Env} {d2 : MachineData} {i : Nat} (h : ∀ q ∈ res, q.2 ≠ i) : gC [] res [] env d2 i = env.vars i := by
  unfold gC
  rw [List.find?_eq_none.mpr fun q hq e ↦ h q hq (by simpa using e)]; rfl

variable {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {A' B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- What a claim's bytes are, for a cut after a call of the allocator. -/
abbrev Same (A : SumAt) (D : SumData) (c : Claim) (d0 : DataMem) (_ : Nat → BitVec 64) (d' : DataMem) : Prop := ∀ q, sumW A D c q → d'.get? q = d0.get? q

/-- **A walk to `malloc`**, then the rest of the claim from its return, `j` its answer. -/
theorem mallocGo (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hS : 368 + rt.budget ≤ S) (hA : AT A D c m S k bs d A' P g st)
    (hsA : Shape L [] [] A') (hsB : Shape L [] [] B) (hri : A'.ret = B.i) {j : Nat} (hrun : walkOf A' (okMalloc A' B j B.i) = true) (hbo : baseOk L B = true)
    (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = [])
    (cont : ∀ st' bs' g', Sg A D c m S bs' st'.data.dmem → AT A D c m S k bs' st'.data.dmem B (Same A D c st.data.dmem) g' st' →
      (g' j = 0 ∧ bs' = bs ∨ bs' = (g' j, 24 * El D) :: bs) → (g' j = 0 → Host.refuses) → (∀ i, i ≠ j → g' i = g i) →
      AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End n bs' st') :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End (n + 1) bs st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have eE : El D = D.rows * 16 := rfl
  have hn := nS_at hA
  have hby := bytes_eval hn
  refine goRun (walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok hC hsA hA (by simp) noOwn hrun (fun lf hk ↦ ?_)
    fun lf st1 hk hm hcs hpc ↦ ?_)
  · unfold okMalloc at hk
    split at hk
    · rename_i l i' hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hs, hk.1.1.1.2]
      exact congrArg (fun r ↦ (Host.addrOf (k + r)).toBitVec) hri
    · rename_i hs; rw [hs]; trivial
    · cases hk
  unfold okMalloc at hk
  split at hk
  · rename_i l i' hs
    rw [hs] at hpc
    obtain ⟨hpc1, hret⟩ := hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hco⟩, hrsp⟩, hrdi⟩ := hk
    have r1 : rspOf st1.data = g 17 := by
      refine (hm.regs .rsp _ hrsp).trans ((ev_ptr (env := A'.envAt k g st.data) (r := 0) (o := 0)).trans ?_)
      rw [Env.base_eq (env := A'.envAt k g st.data) (b := g 17) (n := L.F + 8) (by show (A'.regions g)[0]? = _; rw [Cut.regions_get, hsA.rs]; rfl)]
      exact BitVec.add_zero _
    have e1 : (reg st1.data .rdi).toNat = 24 * El D := by
      rw [show reg st1.data .rdi = _ from (hm.regs .rdi _ hrdi).trans hby]; exact toNat_ofNat_of (by omega)
    refine .done _ (.inr (goCall (.malloc (heapAt' hcl hok hA hm r1 hS) hpc1 (by omega) fun st' bs' hb hr ↦ ?_)))
    have hj : gC [] [(.rax, j)] [] (A'.envAt k g st.data) st'.data j = reg st'.data .rax := by
      unfold gC
      rw [List.find?_cons_of_pos (by simp)]
    obtain ⟨h1, h2⟩ := afterCall (M := Same A D c st.data.dmem) hcl hsg hA hsA hsB hm hco r1 hret hS hb (List.Sublist.refl _)
      (hr.imp (fun h ↦ h.2.1) fun h ↦ ⟨(reg st'.data .rax, (reg st1.data .rdi).toNat), h.1, h.2.2⟩) hbo hln hal hbd id
    refine cont st' bs' _ h1 h2 ?_ ?_ fun i hi ↦ gC_ne fun q hq ↦ ?_
    · rw [hj, ← e1]
      exact hr.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ h.2.2
    · rw [hj]
      intro h0
      exact hr.elim (fun h ↦ h.2.2) fun h ↦ absurd h0 h.1.ne
    · rw [List.mem_singleton] at hq; subst hq; exact fun e ↦ hi e.symm
  · simp only [Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · have h := conds_mem hcs hk
      have : capS.eval (A'.envAt k g st.data) = true := by
        show ((SBool.cmp .ult .W64 _ _).eval _ || _) = true
        rw [ev_ult, hn]
        refine Bool.or_eq_true _ _ |>.mpr (.inl (decide_eq_true ?_))
        rw [toNat_ofNat_of (by omega)]
        show _ < (BitVec.ofNat 64 384307168202282325).toNat
        rw [toNat_ofNat_of (by decide)]; omega
      rw [this] at h; cases h
    · have h := conds_mem hcs hk
      rw [noBytes, null_eval, hby] at h
      have h := congrArg BitVec.toNat (of_decide_eq_true h)
      rw [toNat_ofNat_of (by omega)] at h
      have : 24 * El D = 0 := h
      omega
  · cases hk

/-- **A walk to `free`** of the block `b` at `j`, then the rest of the claim from its return. -/
theorem freeGo (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hS : 368 + rt.budget ≤ S) (hA : AT A D c m S k bs d A' P g st)
    (hsA : Shape L [] [] A') (hsB : Shape L [] [] B) (hri : A'.ret = B.i) {j : Nat} (hrun : walkOf A' (okFree A' B j) = true) (hbo : baseOk L B = true)
    (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = []) {b : BitVec 64 × Nat} (hb : b ∈ bs) (hbj : g j = b.1)
    (cont : ∀ st' g', Sg A D c m S (bs.erase b) st'.data.dmem → AT A D c m S k (bs.erase b) st'.data.dmem B (Same A D c st.data.dmem) g' st' →
      (∀ i, g' i = g i) → AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End n (bs.erase b) st') :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End (n + 1) bs st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have eE : El D = D.rows * 16 := rfl
  have hn := nS_at hA
  refine goRun (walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok hC hsA hA (by simp) noOwn hrun (fun lf hk ↦ ?_)
    fun lf st1 hk hm hcs hpc ↦ ?_)
  · unfold okFree at hk
    split at hk
    · rename_i l i' hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hs, hk.1.1.1.2]
      exact congrArg (fun r ↦ (Host.addrOf (k + r)).toBitVec) hri
    · rename_i hs; rw [hs]; trivial
    · cases hk
  unfold okFree at hk
  split at hk
  · rename_i l i' hs
    rw [hs] at hpc
    obtain ⟨hpc1, hret⟩ := hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hco⟩, hrsp⟩, hrdi⟩ := hk
    have r1 : rspOf st1.data = g 17 := by
      refine (hm.regs .rsp _ hrsp).trans ((ev_ptr (env := A'.envAt k g st.data) (r := 0) (o := 0)).trans ?_)
      rw [Env.base_eq (env := A'.envAt k g st.data) (b := g 17) (n := L.F + 8) (by show (A'.regions g)[0]? = _; rw [Cut.regions_get, hsA.rs]; rfl)]
      exact BitVec.add_zero _
    refine .done _ (.inr (goCall (.free (heapAt' hcl hok hA hm r1 hS) hpc1 hb ((hm.regs .rdi _ hrdi).trans hbj) fun st' hbk ↦ ?_)))
    obtain ⟨h1, h2⟩ := afterCall (M := Same A D c st.data.dmem) hcl hsg hA hsA hsB hm hco r1 hret hS hbk List.erase_sublist (.inl rfl) hbo hln hal hbd id
    exact cont st' _ h1 h2 fun i ↦ gC_ne (by simp)
  · have h := conds_mem hcs hk
    rw [ev_eq, hn] at h
    have h := congrArg BitVec.toNat (of_decide_eq_true h)
    rw [toNat_ofNat_of (by omega)] at h
    have : El D = 0 := h
    omega
  · cases hk

omit [Host] in
theorem sF1 : Shape L [] [] cF1 := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in
theorem sF3 : Shape L [] [] cF3 := ⟨rfl, rfl, rfl, rfl⟩

/-- **At the call of `handle_error`.** -/
theorem errCall (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A')
    (hrun : walkOf A' (okErr A'.ret) = true) (href : Host.refuses) : Eventually (step1Acc (CX A D c m S bs d).Rd (CX A D c m S bs d).Wr Host.exe) VecExit st := by
  refine walkAt (fun _ _ h ↦ h) hp (hcl.ok hsg hcl.mapped) (conOk hcl) hsA hA (by simp) noOwn hrun (fun lf hk ↦ ?_) fun lf st1 hk hm _ hpc ↦ ?_
  · unfold okErr at hk
    split at hk
    · rename_i l i' hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hs, hk.1.2]
      exact congrArg (fun r ↦ (Host.addrOf (k + r)).toBitVec) rfl
    · cases hk
  unfold okErr at hk
  split at hk
  · rename_i hs
    rw [hs] at hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨rfl, -⟩, hrdi⟩ := hk
    exact .done _ ⟨hpc.1, by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; show BitVec.ofNat 64 8 ≠ 0; decide, href⟩
  · cases hk

/-- **After a refused allocation**: the walk to the cut `C` on the way to `handle_error`. -/
theorem toErr {C : Cut2} {j : Nat} (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A')
    (hsC : Shape L [] [] C) (aC : C.aliases = []) (bC : C.bounds = []) (hrun : walkOf A' (okA A' B C j) = true) (hj : g j = 0) :
    Eventually (step1Acc (CX A D c m S bs d).Rd (CX A D c m S bs d).Wr Host.exe) (fun st ↦ ∃ g, AT A D c m S k bs d C (fun _ _ ↦ True) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  refine walkAt (fun _ _ h ↦ h) hp hok (conOk hcl) hsA hA (by simp) noOwn hrun (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨-, rfl⟩, hk⟩ | ⟨h1, -⟩
  · exact .done _ ⟨_, step hok (conOk hcl) hA hsA noOwn hsC hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by rw [aC] at hq; cases hq)
      (fun q hq ↦ by rw [bC] at hq; cases hq) fun _ ↦ trivial⟩
  · have h := conds_mem hcs h1
    rw [nullS, null_eval] at h
    exact absurd hj (of_decide_eq_false h)

/-- **With a buffer the code goes to the zero loops.** -/
theorem zeroStart {j : Nat} (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A')
    {C : Cut2} (hsB : Shape L [] [(51, 192)] B) (aB : B.aliases = [(.var 51, 13, 0)]) (bB : B.bounds = []) (hrun : walkOf A' (okA A' B C j) = true) (hj : g j ≠ 0)
    {b : BitVec 64 × Nat} (hb : b ∈ bs) (hbn : b.2 = 24 * El D) (hbj : g j = b.1) {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ g', (∀ i, i ≠ 51 → i ≠ 52 → g' i = g i) → Q g') :
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d B
      (fun g _ ↦ Q g ∧ g 51 = b.1 + BitVec.ofNat 64 (192 * 0) ∧ g 52 = BitVec.ofNat 64 (8 * (2 * D.rows - 1))) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  obtain ⟨r0, r50⟩ := hcl.rows
  have eE : El D = D.rows * 16 := rfl
  have hn := nS_at hA
  refine walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok (conOk hcl) hsA hA (by simp) noOwn hrun (fun lf hk ↦ ?_)
    fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨⟨h1, -⟩, -⟩ | ⟨-, (h1 | h1) | ⟨rfl, hk⟩⟩
  · have h := conds_mem hcs h1
    rw [nullS, null_eval] at h
    exact absurd (of_decide_eq_true h) hj
  · have h := conds_mem hcs h1
    rw [oneS, ev_ult, hn] at h
    have h := of_decide_eq_true h
    rw [toNat_ofNat_of (by omega)] at h
    have h : El D < (BitVec.ofNat 64 2).toNat := h
    rw [toNat_ofNat_of (by decide)] at h; omega
  · have h := conds_mem hcs h1
    rw [fewS, ev_ult] at h
    have h := of_decide_eq_true h
    have e : (Sym.bin .add .W64 nS (.lit (2 ^ 64 - 2))).eval (A'.envAt k g st.data) = BitVec.ofNat 64 (El D - 2) := by
      show BinOp.apply .add .W64 (nS.eval _) (BitVec.ofNat 64 (2 ^ 64 - 2)) = _
      rw [hn, add64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), toNat_ofNat_of (by omega)]; omega
    rw [e, toNat_ofNat_of (by omega)] at h
    have h : El D - 2 < (BitVec.ofNat 64 7).toNat := h
    rw [toNat_ofNat_of (by decide)] at h; omega
  · have q51 : gOf (σ0 j) (A'.envAt k g st.data) 51 = b.1 := hbj
    have q52 : gOf (σ0 j) (A'.envAt k g st.data) 52 = BitVec.ofNat 64 (8 * (2 * D.rows - 1)) := by
      show BinOp.apply .and .W64 (BinOp.apply .add .W64 (nS.eval _) (BitVec.ofNat 64 (2 ^ 64 - 1))) (BitVec.ofNat 64 (2 ^ 64 - 8)) = _
      rw [hn, add64, and64]
      have e : BitVec.ofNat 64 (El D) + BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.ofNat 64 (El D - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), toNat_ofNat_of (by omega)]; omega
      have hm8 : ∀ v : BitVec 64, v &&& BitVec.ofNat 64 (2 ^ 64 - 8) = (v >>> 3) <<< 3 := fun v ↦ by
        have h : ∀ i : Fin 64, (BitVec.ofNat 64 (2 ^ 64 - 8)).getLsbD i.val = decide (3 ≤ i.val) := by decide +kernel
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_and, h ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        by_cases h5 : 3 ≤ i
        · simp [hi, h5, show ¬ i < 3 by omega, Nat.add_sub_cancel' h5]
        · simp [h5, show i < 3 by omega]
      rw [e, hm8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    have keep : ∀ i, i ≠ 51 → i ≠ 52 → gOf (σ0 j) (A'.envAt k g st.data) i = g i := fun i h1 h2 ↦
      ChunkWalk.gOf_none (by simp [σ0, List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    refine .done _ ⟨_, step hok (conOk hcl) hA hsA noOwn hsB hm hpc hk (by simp) (by simp) (own1 (by
        rw [q51, ← BitVec.add_zero b.1]; exact blkReg (o := 0) hb (hsg.blk b hb).1 (by decide) (by omega))) (fun q hq ↦ ?_)
      (fun q hq ↦ by rw [bB] at hq; cases hq) fun _ ↦ ⟨hQ _ keep, by rw [q51]; exact (BitVec.add_zero _).symm, q52⟩⟩
    rw [aB, List.mem_singleton] at hq
    subst hq
    have e : (B.envAt k (gOf (σ0 j) (A'.envAt k g st.data)) st'.data).base 13 = gOf (σ0 j) (A'.envAt k g st.data) 51 :=
      Env.base_eq (env := B.envAt k _ st'.data) (hsB.own_get (i := 0) rfl _)
    show gOf (σ0 j) (A'.envAt k g st.data) 51 = (B.envAt k _ st'.data).base 13 + BitVec.ofInt 64 0
    rw [e]
    exact (BitVec.add_zero _).symm

end

end

end ProverX64V3Clmul.Whir.SumStrips
