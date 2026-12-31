module

public import ProverAsm.Runtime.X64.Topology.Inner.QuotaEnd
public import ProverAsm.Runtime.X64.Topology.Inner.QuotaScan
import all ProverAsm.Runtime.X64.Topology.Inner.QuotaWalks

/-!
# `quota_v1`'s closure: the file's path is complete

From `57`, the name copied after the path's separator (`Full`): a short path is copied to the frame, with a zero byte
after it, and searched for another one (`QuotaScan`), and `open_c` opens the file; a long one goes to
`run_with_cstr_allocating`. Either way the name is then popped off the path (`pop_call`).
-/

namespace ProverAsm.Runtime.Topo.Inner.Quota

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.CgroupQuotaV1 (code jumpTargets)

@[expose] public section

/-- **The path with the name**, `M` bytes at `P`: up to `e` the old ones, `n` at `p`, or those and a separator; then
the name, of three bytes or more, none of them a separator. -/
def Full (p : BitVec 64) (n : Nat) (d0 d : DataMem) (P : BitVec 64) (M : Nat) : Prop :=
  ∃ e, e + 3 ≤ M ∧ (e = 0 ∨ (e ≤ n + 1 ∧ d.get? (P + BitVec.ofNat 64 (e - 1)) = some 47)) ∧
    (∀ i < e, i < n → d.get? (P + BitVec.ofNat 64 i) = d0.get? (p + BitVec.ofNat 64 i)) ∧
    ∀ i, e ≤ i → i < M → d.get? (P + BitVec.ofNat 64 i) ≠ some 47

/-- The frame's words for the open: the address of the options, and the options. -/
abbrev exO (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(400, fr 496 m0 + BitVec.ofNat 64 408), (408, optW), (416, 1#64)]

end

public section

theorem Full.keep {p P : BitVec 64} {n M : Nat} {d0 d d' : DataMem} (h : Full p n d0 d P M)
    (hk : ∀ i < M, d'.get? (P + BitVec.ofNat 64 i) = d.get? (P + BitVec.ofNat 64 i)) : Full p n d0 d' P M := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  exact ⟨e, h1, h2.imp id fun h ↦ ⟨h.1, by rw [hk _ (by omega)]; exact h.2⟩,
    fun i hi hn ↦ by rw [hk _ (by omega)]; exact h3 i hi hn, fun i hi hn ↦ by rw [hk _ hn]; exact h4 i hi hn⟩

theorem bt_ne {d : DataMem} {a : BitVec 64} (h : d.get? a ≠ some 47) : PathBack.bt d a ≠ 47 := fun h1 ↦ by
  unfold PathBack.bt at h1
  cases h2 : d.get? a with
  | none =>
    rw [h2] at h1
    exact absurd h1 (by decide)
  | some b =>
    rw [h2, Option.getD_some] at h1
    exact h (h2.trans (congrArg some (UInt8.toNat_inj.mp h1)))

/-- **What `pop` leaves of it.** -/
theorem Full.fin {p P : BitVec 64} {n M M' : Nat} {d0 d : DataMem} (h : Full p n d0 d P M)
    (h1 : ∀ s, 0 < s → s + 4 ≤ M → PathBack.bt d (P + BitVec.ofNat 64 s) = 47 →
      (∀ i, s < i → i < M → PathBack.bt d (P + BitVec.ofNat 64 i) ≠ 47) → M' ≤ s)
    (h2 : 3 ≤ M → (∀ i, 1 ≤ i → i < M → PathBack.bt d (P + BitVec.ofNat 64 i) ≠ 47) → M' ≤ 1) :
    Fin p n d0 d P M' := by
  obtain ⟨e, h3, h4, h5, h6⟩ := h
  by_cases he : e ≤ 1
  · exact .inr (h2 (by omega) fun i hi hM ↦ bt_ne (h6 i (by omega) hM))
  · obtain ⟨h7, h8⟩ := h4.resolve_left (by omega)
    have h9 := h1 (e - 1) (by omega) (by omega) (by rw [PathBack.bt, h8]; rfl)
      fun i hi hM ↦ bt_ne (h6 i (by omega) hM)
    exact .inl ⟨by omega, fun i hi ↦ h5 i (by omega) (by omega)⟩

section
variable [Host] {rt : Runtime} {S k n : Nat} {s : Stk} {σ0 σ : RtState} {tb p : BitVec 64}
  {take R : List Blk} {m0 m : MachineData} {P C E L D N : BitVec 64} {ex ex' : List (Nat × BitVec 64)}
  {st : MachineState}

/-- One more word of the frame. -/
theorem Q.fadd (h : Q rt S σ0 take R m0 8 σ P C E L D N ex m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (fr 496 m0 + BitVec.ofNat 64 o) 8 x.toNat) :
    Q rt S σ0 take R m0 8 σ P C E L D N ((o, x) :: ex) m := ⟨h.st.fadd hw, h.r14, h.rbx, h.le, h.le2⟩

/-- A walk that writes below the frame's byte `8` leaves its other bytes. -/
theorem Lf.fbyte (e : Ent rt S σ0 tb take R m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) {Rs L' : List Blk} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf} {ws' : List (Nat × Nat × BitVec 64)}
    (hf : Lf rt S 496 σ0 take R (hd m0) m0 σ L' ex' ws' (wenv 496 m0 (hdr (hd m0) ++ []) Rs m ret) k lim m lf st)
    (hlo : limOk 8 ((hdr (hd m0) ++ ([] : List Blk)).map (·.2)) lim = true) {o : Nat} (h8 : 8 ≤ o) (ho : o < 504) :
    st.data.dmem.get? (fr 496 m0 + BitVec.ofNat 64 o) = m.dmem.get? (fr 496 m0 + BitVec.ofNat 64 o) :=
  hf.same _ fun h ↦ by
    rcases inLim hlo h with h | ⟨w, hw, h⟩
    · rw [fr_off e.c.stk e.c.hF ho, fr_toNat e.c.stk e.c.hF] at h
      omega
    · rw [List.append_nil] at hw
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      exact win_off (e.c.hdr_win hk hg) (frame_scr e.c.stk e.c.hF ho) h

variable (hp : NativeRustcX64.Placed code k) (e : Ent rt S σ0 tb take R m0)
include hp e

/-- **The name popped**, and on: R13 is `0`, or R12 an error whose drop runs no code. -/
theorem pop_call (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 0 σ P C E L D 0#64 ex st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hdi : reg st.data .rdi = reg m0 .rdi)
    (herr : reg st.data .r13 = 0#64 ∨ IoErrOk (reg st.data .r12))
    (hpc : st.pc = Kraken.label! PathBack.popLabel ∧ retOf st.data = Host.addrOf (k + 174)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hS := D'.pop.2
  have hg : reg m0 .rdi ∈ hd m0 := List.mem_cons_self
  obtain ⟨ho, -⟩ := h.st.gOut e.c hS hg
  refine Eventually.bind (stop_apply (D'.pop.1 σ P C.toNat E.toNat) hpc.1 ⟨h.st.call0 e.c hS, ?_, ?_,
    h.st.bufC e.c hS h.memP h.le, fun h0 ↦ ?_, h.st.utf8Table e.c hS⟩) fun st2 h2 ↦ ?_
  · rw [hdi]; exact ho.1
  · rw [hdi]; exact vecW_at (i := 0) h.st (by simp) rfl h.le
  · rw [hdi]; exact h.st.hdr_buf e.c hS hg h.memP h.le h0
  rcases h2 with ⟨h2, h3, M, ef, hv, hM, -, c1, c2⟩ | h2
  rotate_left
  · exact .done _ (.inr h2)
  obtain ⟨M, rfl⟩ := word_bv hv.2.2.1
  rw [hdi] at hv
  have hG : ∀ q, InRange (reg st.data .rdi + 16#64) 8 q → CallG 496 (hd m0) m0 [] [0] q := fun q hq ↦ by
    rw [hdi] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    refine .inr (.inl ⟨0, List.mem_singleton_self _, (by decide : 0 < 2), ?_⟩)
    rw [addr_add]
    exact Hrk.inRange_at ho.1.1.2.1 (by omega)
  have h4 := h.st.call e.c hS ef h3 (L' := bl P C L D) (.refl _) [] [0] hG [] (vecW 1 L D 0#64) rfl rfl rfl (by simp)
    fun _ h ↦ List.mem_append_right _ h
  have h5 : Q rt S σ0 take R m0 8 σ P C M L D 0#64 [] st2.data := ⟨h4.withW fun q hq ↦
      (List.mem_append.mp hq).elim (fun hq ↦ .inr (vecW_ws (gs := hd m0) (i := 0) hv (by decide : 0 < 2) rfl
        q hq)) .inl,
    (ef.post.1.1 .r14 rfl).trans h.r14, (ef.post.1.1 .rbx rfl).trans h.rbx, hv.2.2.2, h.le2⟩
  refine at174 hp e D' h5 ((hU.fin c1 c2).keep fun i hi ↦ ?_) ?_ (h2.trans hpc.2)
  · exact h.st.call_blk e.c hS ef hG (ks := kept 496 []) rfl rfl (h.path (Nat.lt_of_lt_of_le hi hv.2.2.2))
      not_inBlks_nil
  · rw [show reg st2.data .r13 = reg st.data .r13 from ef.post.1.1 .r13 rfl,
      show reg st2.data .r12 = reg st.data .r12 from ef.post.1.1 .r12 rfl]
    exact herr

/-- **The file is open.** -/
theorem at155 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 ex st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hpc : st.pc = Host.addrOf (k + 155)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st :=
  h.st.go0 (n := 2) e.c hp w155 hpc 174 [] (hw P C E L D 0#64) [(0, 0, 8), (0, 16, 32)] h.hr
    ⟨fun st1 hf ↦ pop_call hp e D' (h.leaf hf (d := 0) rfl rfl rfl rfl)
      (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) ((hf.hm.regs .rdi _ rfl).trans (BitVec.add_zero _))
      (.inl (hf.hm.regs .r13 _ rfl)) hf.pc, trivial⟩

/-- **It is not**: the error is in the frame. -/
theorem at166 (D' : Deps rt S tb s) {v : BitVec 64} (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 [(440, v)] st.data)
    (hv : IoErrOk v) (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hpc : st.pc = Host.addrOf (k + 166)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st :=
  h.st.go0 (n := 2) e.c hp w166 hpc 174 [] (hw P C E L D 0#64) [(0, 0, 8), (0, 16, 32)] h.hr
    ⟨fun st1 hf ↦ pop_call hp e D' (h.leaf hf (d := 0) rfl rfl rfl rfl)
      (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) ((hf.hm.regs .rdi _ rfl).trans (BitVec.add_zero _))
      (.inr (by
        rw [show reg st1.data .r12 = v from
          (hf.hm.regs .r12 _ rfl).trans (h.st.fl (o := 440) (List.mem_singleton_self _))]
        exact hv)) hf.pc, trivial⟩

/-- A path with a zero byte: a constant error. -/
theorem at160 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 ex st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hpc : st.pc = Host.addrOf (k + 160)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w160 hpc 0 [] (hw P C E L D 0#64) [(0, 432, 448)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have h1 := hf.fw 440 (.label ".Lanon.d74135bdccc798679365a46b1d65ca28.74") 8
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) (by decide) (by decide +kernel)
  refine at166 hp e D' ((h.leaf hf rfl rfl rfl rfl).fadd h1) ?_
    (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) hf.pc
  have h2 := e.c.keys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ".Lanon.d74135bdccc798679365a46b1d65ca28.74" (by decide +kernel)
  unfold IoErrOk
  rw [show ((Sym.label ".Lanon.d74135bdccc798679365a46b1d65ca28.74").eval (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data
      (Host.addrOf (k + 0)).toBitVec)) = (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.74").toBitVec from rfl,
    h2]
  decide

/-- **The open call's result**, at either call's return. -/
theorem opened (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 [] st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hr : FileRes st.data.dmem (fr 496 m0 + BitVec.ofNat 64 432))
    (hpc : st.pc = Host.addrOf (k + 153) ∨ st.pc = Host.addrOf (k + 316)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  rcases hr with hr | ⟨-, v, hv, hr⟩
  · have no : ∀ {b : Bool}, (SBool.cmp .eq .W32 (.load 0 432 4) (.lit 1)).eval
        (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) = b → b = false := fun {b} hb ↦ by
      rw [← hb]
      show CmpOp.apply .eq .W32 ((Sym.load 0 432 4).eval _) (BitVec.ofNat 64 1) = false
      rw [load_fr hr]
      decide
    rcases hpc with hpc | hpc
    · exact h.st.go0 (n := 2) e.c hp w153 hpc 0 [] (hw P C E L D 0#64) [] h.hr
        ⟨fun st1 hf ↦ (nomatch no hf.hc.1), fun st1 hf ↦ at155 hp e D' (h.leaf hf rfl rfl rfl rfl)
          (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) hf.pc, trivial⟩
    · exact h.st.go0 (n := 2) e.c hp w316 hpc 0 [] (hw P C E L D 0#64) [] h.hr
        ⟨fun st1 hf ↦ (nomatch no hf.hc.1), fun st1 hf ↦ at155 hp e D' (h.leaf hf rfl rfl rfl rfl)
          (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) hf.pc, trivial⟩
  · rw [show fr 496 m0 + BitVec.ofNat 64 432 + 8#64 = fr 496 m0 + BitVec.ofNat 64 440 from addr_add _ _ _] at hr
    have h' := h.fadd hr
    rcases hpc with hpc | hpc
    · exact h'.st.go0 (n := 2) e.c hp w153 hpc 0 [(440, v)] (hw P C E L D 0#64) [] h.hr
        ⟨fun st1 hf ↦ at166 hp e D' (h'.leaf hf rfl rfl rfl rfl) hv
          (hU.keep fun i hi ↦ h'.keep e hf rfl _ (h.path' hi)) hf.pc,
        fun st1 hf ↦ at155 hp e D' (h'.leaf hf rfl rfl rfl rfl)
          (hU.keep fun i hi ↦ h'.keep e hf rfl _ (h.path' hi)) hf.pc, trivial⟩
    · exact h'.st.go0 (n := 2) e.c hp w316 hpc 0 [(440, v)] (hw P C E L D 0#64) [] h.hr
        ⟨fun st1 hf ↦ at166 hp e D' (h'.leaf hf rfl rfl rfl rfl) hv
          (hU.keep fun i hi ↦ h'.keep e hf rfl _ (h.path' hi)) hf.pc,
        fun st1 hf ↦ at155 hp e D' (h'.leaf hf rfl rfl rfl rfl)
          (hU.keep fun i hi ↦ h'.keep e hf rfl _ (h.path' hi)) hf.pc, trivial⟩

omit hp e in
/-- What the open calls write. -/
theorem open_wr {a q : BitVec 64} (ha : a = fr 496 m0 + BitVec.ofNat 64 432) (h : InRange a 16 q ∨ OsfG q) :
    CallG 496 (hd m0) m0 [(432, 16)] [] q := by
  subst ha
  exact h.elim (fun h ↦ .inl ⟨_, List.mem_singleton_self _, h⟩) fun h ↦ .inr (.inr (.inl h))

/-- **`open_c`** of the path in the frame. -/
theorem at149 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 (exO m0) st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hE : E.toNat ≤ 383)
    (hz : st.data.dmem.get? (fr 496 m0 + BitVec.ofNat 64 (16 + E.toNat)) = some 0)
    (hpc : st.pc = Host.addrOf (k + 149)) : Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w149 hpc 153 (exO m0) (hw P C E L D 0#64) [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D'.opn.2
  have hk := h.keep e hf rfl
  have h1 := h.leaf hf (d := 0) rfl rfl rfl rfl
  have hdi : reg st1.data .rdi = fr 496 m0 + BitVec.ofNat 64 432 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 504) rfl 432)
  have hsi : reg st1.data .rsi = fr 496 m0 + BitVec.ofNat 64 16 :=
    (hf.hm.regs .rsi _ rfl).trans (eval_ptr (sz := 504) rfl 16)
  have hdx : reg st1.data .rdx = fr 496 m0 + BitVec.ofNat 64 408 :=
    (hf.hm.regs .rdx _ rfl).trans (eval_ptr (sz := 504) rfl 408)
  obtain ⟨hp1, -⟩ := h1.st.fOut e.c hS (o := 16) (n := E.toNat + 1) (by decide) (by omega) (by omega)
  refine Eventually.bind (stop_apply (D'.opn.1 σ) hf.pc.1 ⟨h1.st.ioOk e.c hS (L' := bl P C L D) (.refl _), ?_, ?_,
    E.toNat, ?_, ?_, ?_⟩) fun st2 h2 ↦ ?_
  · rw [hdi]; exact (h1.st.fOut e.c hS (o := 432) (n := 16) (by decide) (by decide) (by decide)).1
  · rw [hdi, hdx]; exact h1.st.opts e.c hS (by decide) (by decide) (by simp) (by simp)
  · rw [hsi]; exact hp1.1.1
  · rw [hsi]; exact hp1.2
  · rw [hsi, addr_add]
    exact (Lf.fbyte e h.st.body.kept hf rfl (by omega) (by omega)).trans hz
  rcases h2 with ⟨h2, h3, σ', ef, hr⟩ | h2
  rotate_left
  · exact .done _ (.inr h2)
  obtain ⟨h4, h5⟩ := h1.callN e hS ef h3 [(432, 16)] (fun q hq ↦ open_wr hdi hq) []
  rw [hdi] at hr
  exact opened hp e D' h4 (hU.keep fun i hi ↦ (h5 _ (h.path' hi)).trans (hk _ (h.path' hi))) hr
    (.inl (h2.trans hf.pc.2))

/-- **A long path.** -/
theorem at311 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 (exO m0) st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hE : 384 ≤ E.toNat) (h15 : reg st.data .r15 = E)
    (hsi : reg st.data .rsi = P) (hpc : st.pc = Host.addrOf (k + 311)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w311 hpc 316 (exO m0) (hw P C E L D 0#64) [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D'.cstr.2
  have hk := h.keep e hf rfl
  have h1 := h.leaf hf (d := 0) rfl rfl rfl rfl
  have hdi : reg st1.data .rdi = fr 496 m0 + BitVec.ofNat 64 432 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 504) rfl 432)
  have hsi1 : reg st1.data .rsi = P := (hf.hm.regs .rsi _ rfl).trans hsi
  have hdx : reg st1.data .rdx = E := (hf.hm.regs .rdx _ rfl).trans h15
  have hcx : reg st1.data .rcx = fr 496 m0 + BitVec.ofNat 64 400 :=
    (hf.hm.regs .rcx _ rfl).trans (eval_ptr (sz := 504) rfl 400)
  obtain ⟨hp1, -⟩ := h1.st.fOut e.c hS (o := 400) (n := 8) (by decide) (by decide) (by decide)
  refine Eventually.bind (stop_apply (D'.cstr.1 σ (fr 496 m0 + BitVec.ofNat 64 408)) hf.pc.1
    ⟨h1.st.ioOk e.c hS (L' := bl P C L D) (.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) fun st2 h2 ↦ ?_
  · rw [hdi]; exact (h1.st.fOut e.c hS (o := 432) (n := 16) (by decide) (by decide) (by decide)).1
  · rw [hdx]; exact hE
  · rw [hsi1, hdx]; exact h1.st.bufC e.c hS h1.memP h1.le
  · rw [hcx]; exact hp1.1.1
  · rw [hdi, hcx]
    unfold Apart
    rw [fr_off e.c.stk e.c.hF (by decide), fr_off e.c.stk e.c.hF (by decide)]
    omega
  · rw [hcx]; exact hp1.2
  · rw [hcx]; exact h1.st.frm.saved (400, _) (List.mem_append_left _ (by simp))
  · rw [hdi]; exact h1.st.opts e.c hS (by decide) (by decide) (by simp) (by simp)
  rcases h2 with ⟨h2, h3, σ', ef, hr⟩ | h2
  rotate_left
  · exact .done _ (.inr h2)
  obtain ⟨h4, h5⟩ := h1.callN e hS ef h3 [(432, 16)] (fun q hq ↦ open_wr hdi hq) []
  rw [hdi] at hr
  exact opened hp e D' h4 (hU.keep fun i hi ↦ (h5 _ (h.path' hi)).trans (hk _ (h.path' hi))) hr
    (.inr (h2.trans hf.pc.2))

/-- **The zero byte and the search for another.** -/
theorem at73 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 (exO m0) st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hE : E.toNat ≤ 383) (h15 : reg st.data .r15 = E)
    (h12 : reg st.data .r12 = fr 496 m0 + BitVec.ofNat 64 16) (hpc : st.pc = Host.addrOf (k + 73)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hA : ∀ {m : MachineData} {d : Nat}, Q rt S σ0 take R m0 d σ P C E L D 0#64 (exO m0) m →
      reg m .rbp = fr 496 m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 472 := fun h ↦ by
    rw [h.st.rbp, addr_add]
  have hrd : ∀ {m : MachineData} {d : Nat}, Q rt S σ0 take R m0 d σ P C E L D 0#64 (exO m0) m →
      PerfCores.Rd m.dmem (fr 496 m0 + BitVec.ofNat 64 16) (E.toNat + 1) := fun h ↦ by
    have h1 := e.c.stk.1
    have h2 := e.c.stk.2.1
    have h3 := e.c.hF
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [addr_add]
      exact h.st.body.stack e.c.pre e.c.ok.2.2 _ (frame_scr e.c.stk e.c.hF (by omega))
    · unfold NoWrap
      rw [fr_off e.c.stk e.c.hF (by decide)]
      omega
  refine Eventually.bind (QuotaScan.store_run hp (hrd h) hE (hA h) (by rw [h15]) hpc) fun st1 ⟨h1, h2, h3⟩ ↦ ?_
  obtain ⟨h4, h5⟩ := h.st.wrF e.c h2 rfl (o := 16) (len := 384) (fun q hq ↦ PerfCores.inRange_piece (by omega) hq)
    (by decide)
  have h6 : Q rt S σ0 take R m0 8 σ P C E L D 0#64 (exO m0) st1.data :=
    ⟨h4, (h2.regs .r14 rfl).trans h.r14, (h2.regs .rbx rfl).trans h.rbx, h.le, h.le2⟩
  have hr : ((Kraken.label! ".LCPI1110_0").toBitVec, 16) ∈ topoImageReads :=
    topoReads_lab (l := ".LCPI1110_0") (n := 16) (by decide +kernel)
  obtain ⟨h7, h8⟩ := e.c.img_named (.inl hr)
  refine Eventually.bind (QuotaScan.scan_run hp hE (hrd h6)
    ⟨fun i hi ↦ h4.body.kept _ (e.c.named_zone (h8 i hi)) (e.c.keys.named (h8 i hi)).1, h7⟩
    (e.c.keys.2.2.2.2.2.2.2.2.2.2.2.1 ".LCPI1110_0" (by decide +kernel)) (hA h6)
    ((h2.regs .r12 rfl).trans h12) (by rw [h2.regs .r15 rfl, h15]) h1) fun st2 ⟨h9, h10⟩ ↦ ?_
  have h11 := h6.same h9 rfl rfl rfl
  have hU2 : Full p n m0.dmem st2.data.dmem P E.toNat := hU.keep fun i hi ↦ by
    rw [h9.mem]
    exact h5 _ (h.path' hi)
  rcases h10 with h10 | h10
  · refine at149 hp e D' h11 hU2 hE ?_ h10
    rw [h9.mem, ← addr_add]
    exact h3
  · exact at160 hp e D' h11 hU2 h10

/-- **A short path** is copied to the frame. -/
theorem at69 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 (exO m0) st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (hE : E.toNat ≤ 383) (h15 : reg st.data .r15 = E)
    (hsi : reg st.data .rsi = P) (hpc : st.pc = Host.addrOf (k + 69)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.goS (n := 2) (l := "memcpy") e.c hp w69 (by unfold Slot; decide +kernel) rfl hpc 73 (exO m0)
    (hw P C E L D 0#64) [(0, 0, 8)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hk := h.keep e hf rfl
  have h1 := h.leaf hf (d := 0) rfl rfl rfl rfl
  have hrd := (h1.st.bufRd h1.memP).take h1.le
  have h16 : reg st1.data .r12 = fr 496 m0 + BitVec.ofNat 64 16 :=
    (hf.hm.regs .r12 _ rfl).trans (eval_ptr (sz := 504) rfl 16)
  refine Eventually.bind (h1.st.cpyF e.c D'.mem.1 D'.mem.2 hf.pc (o := 16) (len := 384) (n := E.toNat) (s := P)
    (by decide) (by decide) (by decide) (by omega) ((hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 504) rfl 16))
    ((hf.hm.regs .rsi _ rfl).trans hsi) (congrArg BitVec.toNat ((hf.hm.regs .rdx _ rfl).trans h15)) hrd.1 hrd.2
    (fun i hi hs ↦ zone_off_stack e.c.pre e.c.ok.2.2 hs (h1.st.body.zone _ (h1.path' hi))) (exO m0)
    (fun _ h ↦ h) rfl) fun st2 ⟨⟨h2, σ', h3⟩, h4, h5⟩ ↦ ?_
  exact at73 hp e D' ⟨h3, (h4 .r14 rfl).trans h1.r14, (h4 .rbx rfl).trans h1.rbx, h.le, h.le2⟩
    (hU.keep fun i hi ↦ (h5 _ (h.path' hi)).trans (hk _ (h.path' hi))) hE
    (((h4 .r15 rfl).trans (hf.hm.regs .r15 _ rfl)).trans h15) ((h4 .r12 rfl).trans h16) h2

/-- **The path is long or short.** -/
theorem at67 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D 0#64 (exO m0) st.data)
    (hU : Full p n m0.dmem st.data.dmem P E.toNat) (h15 : reg st.data .r15 = E)
    (hsi : reg st.data .rsi = P) (hpc : st.pc = Host.addrOf (k + 67)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  have hv : ((Sym.reg .r15).eval (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
      E.toNat := congrArg BitVec.toNat h15
  have hl : ((Sym.lit 383).eval (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat =
      383 := rfl
  refine h.st.go0 (n := 2) e.c hp w67 hpc 0 (exO m0) (hw P C E L D 0#64) [] h.hr
    ⟨fun st1 hf ↦ at311 hp e D' (h.leaf hf rfl rfl rfl rfl) (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) ?_
        ((hf.hm.regs .r15 _ rfl).trans h15) ((hf.hm.regs .rsi _ rfl).trans hsi) hf.pc,
      fun st1 hf ↦ at69 hp e D' (h.leaf hf rfl rfl rfl rfl) (hU.keep fun i hi ↦ h.keep e hf rfl _ (h.path' hi)) ?_
        ((hf.hm.regs .r15 _ rfl).trans h15) ((hf.hm.regs .rsi _ rfl).trans hsi) hf.pc, trivial⟩
  · have := gt64 hf.hc.1
    omega
  · have := le_max hf.hc.1
    omega

/-- **The name is copied**: the path's length, an empty line, the options. -/
theorem at57 (D' : Deps rt S tb s) (h : Q rt S σ0 take R m0 8 σ P C E L D N ex st.data)
    {j : Nat} (hU : Full p n m0.dmem st.data.dmem P (E.toNat + j)) (hC : E.toNat + j ≤ C.toNat)
    (h12 : reg st.data .r12 = E) (h15 : (reg st.data .r15).toNat = j) (hpc : st.pc = Host.addrOf (k + 57)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 take m0 p n) st := by
  refine h.st.go0 (n := 2) e.c hp w57 hpc 0 [] [(0, 0, C), (0, 8, P), (1, 0, D), (1, 8, L)]
    [(0, 400, 424), (1, 16, 24), (2, 16, 24)] h.hr ⟨fun st1 hf ↦ ?_, trivial⟩
  have hk := h.keep e hf rfl
  have lt8 : ∀ {x : BitVec 64}, x.toNat < 256 ^ 8 := fun {x} ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
  have w1 := hf.fw 400 (.ptr 0 408) 8 lt8 (by decide) (by decide +kernel)
  have w2 := hf.fw 408 (.lit 1881195675648) 8 lt8 (by decide) (by decide +kernel)
  have w3 := hf.fw 416 (.lit 1) 8 lt8 (by decide) (by decide +kernel)
  have w4 := hf.gw 0 16 (.bin .add .W64 (.reg .r15) (.reg .r12)) (by decide : 0 < 2) (by decide) (by decide +kernel)
  have w5 := hf.gw 1 16 (.lit 0) (by decide : 1 < 2) (by decide) (by decide +kernel)
  have e1 : reg st1.data .r15 = (Sym.bin .add .W64 (.reg .r15) (.reg .r12)).eval
      (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) := hf.hm.regs .r15 _ rfl
  have hM : ((Sym.bin .add .W64 (.reg .r15) (.reg .r12)).eval
      (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec)).toNat = E.toNat + j := by
    rw [add64]
    show (reg st.data .r15 + reg st.data .r12).toNat = _
    have := C.isLt
    rw [h12, BitVec.toNat_add, h15, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  generalize (Sym.bin .add .W64 (.reg .r15) (.reg .r12)).eval
      (wenv 496 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) = M at w4 e1 hM
  have h1 := ((((hf.state 8 rfl rfl).fadd w3).fadd w2).fadd w1).withW (ws' := hw P C M L D 0#64) fun q hq ↦ by
    simp only [hw, vecW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inr ⟨(by decide : 0 < 2), show 16 + 8 ≤ 24 by decide, w4⟩
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact .inr ⟨(by decide : 1 < 2), show 16 + 8 ≤ 24 by decide, w5⟩
  have h2 : Q rt S σ0 take R m0 8 σ P C M L D 0#64 (exO m0) st1.data := by
    refine ⟨h1.sub (fun q hq ↦ ?_) fun _ h ↦ h, (hf.hm.regs .r14 _ rfl).trans (BitVec.add_zero _),
      (hf.hm.regs .rbx _ rfl).trans (BitVec.add_zero _), by omega, Nat.zero_le _⟩
    exact hq
  refine at67 hp e D' h2 ?_ e1 ((hf.hm.regs .rsi _ rfl).trans (h.st.gl (g := 0) (o := 8) (by simp))) hf.pc
  rw [hM]
  exact hU.keep fun i hi ↦ hk _ (h.path (by omega))

end

end

end ProverAsm.Runtime.Topo.Inner.Quota
