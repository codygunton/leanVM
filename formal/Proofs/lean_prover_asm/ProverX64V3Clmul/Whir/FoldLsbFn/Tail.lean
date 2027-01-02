module

public import ProverX64V3Clmul.Whir.FoldLsbFn.Tasks
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Keccak.X64.HashMany.TlOut
import all ProverX64V3Clmul.Whir.FoldLsbFn.Walks
import ProverAsm.Heavy
import all ProverX64V3Clmul.Whir.FoldLsbFn.Walks

/-!
# `fold_lsb` meets its contract (x86-64)

`tail`: from the tasks' end to the return: `IN_TASK` cleared, the `Vec` written. `foldLsb_spec`: **`FoldLsbSpec`**, from the contracts of `malloc`, of `__tls_get_addr` and of the pool's `drain`. Its
only end besides the return is the refused `malloc`.
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverX64V3Clmul.Whir.FnDisp (Since off_of_inRange)

set_option Elab.async false

/-- The ghosts at the tasks' end. -/
private def gT [Kraken.Labels] (sc : Scratches) (m : MachineData) (h : BitVec 64) (p : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 20 then itA sc else if j = 23 then h else if j = 24 then p else fixedG m F j

def limX : List (Nat × Nat × Nat) := [(1, 0, 1), (2, 0, 24)]

theorem k180 : exitOk F c180.toCut w180.S0 (.var 16) limX = true ∧ (∀ i < 1, findWrite 1 i w180.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 2 i w180.S0.mem = some (.var 23, i) ∧ findWrite 2 (8 + i) w180.S0.mem = some (.var 24, i) ∧ findWrite 2 (16 + i) w180.S0.mem = some (.var 23, i)) := by decide +kernel

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {xs : List E} {r : E} {m : MachineData} {k : Nat}

omit [Host] in
/-- The elements made are the model's. -/
theorem made_vec {d : DataMem} {p : BitVec 64} (h : Made d p xs r) (hn : NoWrap p (24 * (xs.length / 2))) :
    (ProverAsm.Model.Whir.Recursive.foldLsb xs.toArray r).toList.length = xs.length / 2 ∧ EsAt d p (ProverAsm.Model.Whir.Recursive.foldLsb xs.toArray r).toList := by
  rw [ProverAsm.Model.Whir.Recursive.foldLsb_eq]
  have hl : (LeanVM.Prover.foldPairsA r xs.toArray).toList.length = xs.length / 2 := by simp [LeanVM.Prover.foldPairsA]
  have H : ∀ j (hj : j < (LeanVM.Prover.foldPairsA r xs.toArray).toList.length), BytesAt d (p + BitVec.ofNat 64 (24 * j)) (LeanVM.Prover.foldPairsA r xs.toArray).toList[j].toBytes := by
    intro j hj i hi
    have hi : i < 24 := hi
    have e : (LeanVM.Prover.foldPairsA r xs.toArray).toList[j] = ProverAsm.Model.Whir.Recursive.interp (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) r := by
      rw [ProverAsm.Model.Whir.Recursive.interp_eq]
      simp [LeanVM.Prover.foldPairsA, show 2 * j < xs.length by omega, show 2 * j + 1 < xs.length by omega]
    rw [add_ofNat_add, h j (by omega) i hi]
    simp only [e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have B := ProverAsm.Keccak.X64.HashMany.bytesAt_flatMap (d := d) (f := E.toBytes) (c := 24) (fun _ ↦ rfl) _ p H
  exact ⟨hl, by rw [hl]; exact hn, B⟩

/-- **From the tasks' end to the return.** -/
theorem tail (hp : Placed Whir.WhirFoldLsb.code k) (h : FoldLsbPre rt S σ T pool wp cell sc xs r m) (hS : F ≤ S) {p : BitVec 64} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {st : MachineState}
    (M : Mid k rt S σ T pool wp cell sc xs r m p σ2 l2 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ FoldLsbPost rt S σ T pool wp cell sc xs r m st'.data) st := by
  have hc := fnOk h
  have hn := len_lt h
  have P := M.since
  obtain ⟨n1, n2, n3, n4, n5⟩ := frN h hS
  have hF' : 192 ≤ S := hS
  have lo : ∀ j < 18, gT sc m (BitVec.ofNat 64 (xs.length / 2)) p j = fixedG m F j := fun j hj ↦ by
    unfold gT; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  generalize hg : gT sc m (BitVec.ofNat 64 (xs.length / 2)) p = g at lo
  have g20 : g 20 = itA sc := by rw [← hg]; rfl
  have g23 : g 23 = BitVec.ofNat 64 (xs.length / 2) := by rw [← hg]; rfl
  have g24 : g 24 = p := by rw [← hg]; rfl
  have hf : Fixed m F g := ⟨fun r ↦ (lo _ (by cases r <;> decide)).trans (fixedG_reg _ _ r), (lo 16 (by decide)).trans rfl, by
    rw [lo 17 (by decide)]; exact BitVec.sub_add_cancel _ _⟩
  have g17 : g 17 = F0 m - 8#64 := by rw [lo 17 (by decide)]; show rspOf m - BitVec.ofNat 64 192 = rspOf m - 184#64 - 8#64; bv_omega
  have g5 : g 5 = reg m .rdi := hf.regs .rdi
  have mit : (itA sc, 1) ∈ rw xs sc m ++ ro := List.mem_append_left _ it_mem
  have mre : (reg m .rdi, 24) ∈ rw xs sc m ++ ro := List.mem_append_left _ (by simp [rw])
  have hpw : Apart (itA sc) 1 (reg m .rdi) 24 := by
    have hpw : (rw xs sc m).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := h.apart.pw
    simp only [rw, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
    have := hpw.1.2.2
    unfold Apart at this ⊢; exact this.symm
  have hst : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ rw xs sc m ++ ro → NoWrap a n ∧ (a.toNat + n ≤ (F0 m).toNat - 8 ∨ (F0 m).toNat + 192 ≤ a.toNat) := fun hr ↦ by
    obtain ⟨⟨h1, h2⟩, -⟩ := h.apart.entry hr
    have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold Apart at h2
    rw [e] at h2
    exact ⟨h1, by simp only at h2; omega⟩
  obtain ⟨i1, i2⟩ := hst mit
  obtain ⟨j1, j2⟩ := hst mre
  have rgs : c180.regions g = [(F0 m - 8#64, 200), (itA sc, 1), (reg m .rdi, 24)] := by
    show [(g 17, 200), (g 20, 1), (g 5, 24)] = _
    rw [g17, g20, g5]
  have hwf : (c180.envAt k g st.data).WFRo := by
    have rg : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (c180.envAt k g st.data).regions[i]? = some (b, n) → (i = 0 ∧ b = F0 m - 8#64 ∧ n = 200) ∨ (i = 1 ∧ b = itA sc ∧ n = 1) ∨ (i = 2 ∧ b = reg m .rdi ∧ n = 24) := fun {i b n} hb ↦ by
      have hb : (c180.regions g)[i]? = some (b, n) := hb
      rw [rgs] at hb
      match i, hb with
      | 0, hb => cases hb; exact .inl ⟨rfl, rfl, rfl⟩
      | 1, hb => cases hb; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      | 2, hb => cases hb; exact .inr (.inr ⟨rfl, rfl, rfl⟩)
      | i + 3, hb => cases hb
    unfold NoWrap at i1 j1
    unfold Apart at hpw
    refine ⟨fun i b n hb ↦ ?_, fun i b n hb j hj ↦ ?_, fun i i' b b' n n' _ hne hb hb' ↦ ?_⟩
    · rcases rg hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> omega
    · rcases rg hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · have hs : scratchRet m S (F0 m - 8#64 + BitVec.ofNat 64 j) := hc.stk.2 (by
          show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        obtain ⟨j, hj, e⟩ := off_of_inRange hs
        exact P.mapped (hc.stk_disp hs) (by rw [e]; exact h.rt.1.2.2 j hj)
      · exact P.mapped (hc.reg_disp mit (inRange_lt hj) (h.inTask.1 j hj)) (h.inTask.1 j hj)
      · exact P.mapped (hc.reg_disp mre (inRange_lt hj) (h.result j hj)) (h.result j hj)
    · rcases rg hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases rg hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact absurd rfl hne | omega
  have b0 : (c180.envAt k g st.data).base 0 = F0 m - 8#64 := g17
  have z : ∀ x : BitVec 64, x = x + BitVec.ofInt 64 0 := fun x ↦ (BitVec.add_zero x).symm
  have hm0 : Match (c180.envAt k g st.data) c180.S st.data := by
    refine Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) fun _ h ↦ (nomatch h)
    · have hq : q ∈ ([(.rsp, .ptr 0 8), (.rbx, .var 23), (.r14, .var 5), (.rbp, .var 24)] : List (Reg64 × Sym)) := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine M.rsp.trans ?_
        show F0 m = (c180.envAt k g st.data).base 0 + BitVec.ofInt 64 8
        rw [b0]; exact (BitVec.sub_add_cancel _ _).symm
      · exact M.rbx.trans g23.symm
      · exact M.r14.trans g5.symm
      · exact M.rbp.trans g24.symm
    · have key : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ frameW sc m → ∀ i < 8, st.data.dmem.get? (F0 m - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf v i) := fun {o v} ho i hi ↦ by
        have := (M.frame _ ho).byte hi
        rw [← off8, add_ofNat_add] at this
        rw [this, LibcWitness.byteOf_eq]
      have hF := hf.regs
      have hw : w ∈ (⟨0, 16, 8, .var 20⟩ :: saved : List Write) := hw
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g 20) i)
        rw [b0, g20]; exact key (o := 8) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g 16) i)
        rw [b0, hf.ret]; exact key (o := 184) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g Reg64.rbp.idx) i)
        rw [b0, hF]; exact key (o := 176) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g Reg64.r15.idx) i)
        rw [b0, hF]; exact key (o := 168) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g Reg64.r14.idx) i)
        rw [b0, hF]; exact key (o := 160) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g Reg64.r13.idx) i)
        rw [b0, hF]; exact key (o := 152) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g Reg64.r12.idx) i)
        rw [b0, hF]; exact key (o := 144) (by simp [frameW]) i hi
      · show st.data.dmem.get? ((c180.envAt k g st.data).base 0 + _) = some (Sym.byteOf (g Reg64.rbx.idx) i)
        rw [b0, hF]; exact key (o := 136) (by simp [frameW]) i hi
    · have hq : q ∈ ([(.var 20, 1, 0), (.var 5, 2, 0)] : List (Sym × Nat × Int)) := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact z _
  refine walk_then hp w180 hwf ⟨trivial, trivial⟩ M.pc hm0 ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨k1, k2, k3⟩ := k180
  obtain ⟨e1, e2, e3⟩ := hf.exit (A := c180.toCut) hm hpc k1
  have hw : writesWithin w180.S0 limX = true := by
    have := k1
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have rng : ∀ {a q : BitVec 64} {n : Nat}, NoWrap a n → a.toNat ≤ q.toNat → q.toNat < a.toNat + n → InRange a n q := fun {a q n} hn h1 h2 ↦ by
    unfold NoWrap at hn; exact (Sym.inRange_iff (by omega)).2 ⟨h1, h2⟩
  have hso : SameOutside st.data.dmem st'.data.dmem (Xw sc m) := (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b, sz, hb, h1, h2⟩ ↦ by
    have hb : (c180.regions g)[x.1]? = some (b, sz) := hb
    rw [rgs] at hb
    simp only [limX, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases hb; exact .inl (rng i1 (by simpa using h1) h2)
    · cases hb; exact .inr (rng j1 (by simpa using h1) h2)
  have Q := P.quiet hc hso (hm.kept_ro hwf) (xw_rw h) fun q hq ↦ .inr (.inl hq)
  -- what the tail wrote
  have mem : ∀ {r i t : Nat} {b : BitVec 64} {n : Nat} {s : Sym}, (c180.regions g)[r]? = some (b, n) → i < n → findWrite r i w180.S0.mem = some (s, t) →
      st'.data.dmem.get? (b + BitVec.ofNat 64 i) = some (Sym.byteOf (s.eval (c180.envAt k g st.data)) t) := fun {r i t b n s} hb hi hw ↦ by
    rw [hm.mem r b n hb i hi]; unfold memByte; rw [hw]
  have wrd : ∀ {o : Nat} {v : BitVec 64}, (∀ i < 8, st'.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i)) → UsizeAt st'.data.dmem (off (reg m .rdi) o) v.toNat := fun {o v} hv ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (wordAt_of_digits v.isLt fun i hi ↦ by
      show st'.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _
      rw [add_ofNat_add, hv i hi, LibcWitness.byteOf_eq]) v.isLt
  have r2 : (c180.regions g)[2]? = some (reg m .rdi, 24) := by rw [rgs]; rfl
  have hh : (BitVec.ofNat 64 (xs.length / 2)).toNat = xs.length / 2 := by rw [BitVec.toNat_ofNat]; omega
  have w0 : UsizeAt st'.data.dmem (reg m .rdi) (xs.length / 2) := by
    have := wrd (o := 0) fun i hi ↦ by rw [Nat.zero_add]; exact mem r2 (by omega) (k3 i hi).1
    rwa [show (Sym.var 23).eval (c180.envAt k g st.data) = _ from g23, hh, show off (reg m .rdi) 0 = reg m .rdi from BitVec.add_zero _] at this
  have w8 : UsizeAt st'.data.dmem (off (reg m .rdi) 8) p.toNat := by
    have := wrd (o := 8) fun i hi ↦ mem r2 (by omega) (k3 i hi).2.1
    rwa [show (Sym.var 24).eval (c180.envAt k g st.data) = _ from g24] at this
  have w16 : UsizeAt st'.data.dmem (off (reg m .rdi) 16) (xs.length / 2) := by
    have := wrd (o := 16) fun i hi ↦ mem r2 (by omega) (k3 i hi).2.2
    rwa [show (Sym.var 23).eval (c180.envAt k g st.data) = _ from g23, hh] at this
  have itz : st'.data.dmem.get? (itA sc) = m.dmem.get? (itA sc) := by
    have h1 := mem (r := 1) (i := 0) (by rw [rgs]; rfl) (by decide) (k2 0 (by decide))
    have h2 := (WordAt.byte h.inTask (i := 0) (by decide))
    rw [BitVec.add_zero] at h1 h2
    exact h1.trans h2.symm
  -- the buffer
  have made : NoWrap p (24 * (xs.length / 2)) ∧ Made st'.data.dmem p xs r := by
    rcases Nat.eq_zero_or_pos (xs.length / 2) with h0 | h0
    · exact ⟨by rw [h0]; unfold NoWrap; have := p.isLt; omega, fun j hj ↦ by omega⟩
    · obtain ⟨c1, c2, c3, c4⟩ := M.buf h0
      have hnw : NoWrap p (24 * (xs.length / 2)) := (P.rt.1.2.1.2.2 _ c1).2.1
      refine ⟨hnw, fun j hj i hi ↦ (hso _ fun hx ↦ ?_).trans (c4 j hj i hi)⟩
      have hin : InRange p (24 * (xs.length / 2)) (p + BitVec.ofNat 64 (24 * j + i)) := inRange_lt (by omega)
      obtain ⟨⟨r, hr, hx⟩, hmm⟩ := xw_rw h _ hx
      exact hc.reg_disp (List.mem_append_left _ hr) hx hmm (FnDisp.rt_disp (P.new c1 c2 hin))
  obtain ⟨len, es⟩ := made_vec made.2 made.1
  refine ⟨e1, e2, σ2, l2, p, Q.rt, ⟨e3, Q.kept⟩, hm.df.trans M.df, fun q hq ↦ ?_, ⟨⟨xs.length / 2, w0, w8, by rw [len]; exact w16, by rw [len], by omega, M.ptr.1, M.ptr.2⟩, es⟩, w0, fun h0 ↦ ?_⟩
  · by_cases hi : InRange (itA sc) 1 q
    · rw [FnDisp.inRange_one hi]; exact itz
    · exact Q.same q fun hx ↦ hx.elim (fun hx ↦ hq (.inl hx)) fun hx ↦ hx.elim hi fun hx ↦ hq (.inr hx)
  · obtain ⟨c1, c2, c3, -⟩ := M.buf h0
    refine ⟨⟨⟨(Q.rt.1.2.1.2.2 _ c1).1, made.1, fun i hi ↦ ?_⟩, c1, .inl c2⟩, fun hx ↦ ?_⟩
    · have hin : InRange p (24 * (xs.length / 2)) (p + BitVec.ofNat 64 i) := inRange_lt hi
      have hr := Q.new c1 c2 hin
      exact ⟨.inr (.inr hr), (Q.block c1 c3 hin).1.1, fun hs ↦ hc.stk_disp hs (FnDisp.rt_disp hr)⟩
    · obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
      exact c3 i (List.mem_range.mp hi) e.symm

/-- **`fold_lsb` meets its contract**, with `Sd` bytes of stack for a claim on the pool and `S0` for a call of the C library: `Sd + 320` and `S0 + 192` bytes in all. -/
theorem foldLsb_spec (hp : Placed Whir.WhirFoldLsb.code k) {kc : Nat} (hpc : Placed Closure0Closure0Closure0.code kc) {S0 Sd o : Nat} {tb : BitVec 64} (hS0 : S0 + 192 ≤ S) (hSd : Sd + 320 ≤ S)
    (h760 : 760 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) (hmal : MallocSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine rt Sd cell o) :
    FoldLsbSpec k rt S cell tb o := by
  rintro σ T pool wp sc xs r rfl rfl m h
  have he : (Kraken.label! Whir.WhirFoldLsb.entryLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  have hS : F ≤ S := by show 192 ≤ S; omega
  rw [he]
  have fin : ∀ {p : BitVec 64} {st : MachineState}, (∃ σ2 l2, Mid k rt S σ T pool wp cell sc xs r m p σ2 l2 st) → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ FoldLsbPost rt S σ T pool wp cell sc xs r m st.data) ∨ StageStop (foldLsbStage k) ⟨m, Host.addrOf k⟩ st) st :=
    fun ⟨_, _, M⟩ ↦ (tail hp h hS M).mono fun _ h ↦ .inl h
  refine (toBuffer hp h hS0 hmal).bind fun st1 h1 ↦ h1.elim (fun ⟨new, g, hA⟩ ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  refine (toTasks hp h hS0 htls hplt hA).bind fun st2 h2 ↦ h2.elim (fun ⟨g, hB⟩ ↦ ?_) fun ⟨g, hB⟩ ↦ ?_
  · exact (lone hp hpc h (by omega) hB).bind fun _ M ↦ fin M
  · exact (pooled hp hpc h hSd h760 hbud hd hB).bind fun _ M ↦ fin M

#guard_axioms foldLsb_spec

end

end ProverX64V3Clmul.Whir.FoldLsbFn
