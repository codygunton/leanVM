module

public import ProverAsm.Bus.X64.Balance.Runs.TaskLoop
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Heavy

/-!
# The first task in `leaf::prove_balance` (directives 2280 to 2380)

- `first_next`: the first call of `next` (2280 to 2281). `first_size`: the number of the tasks that the group's iterator has left (2281 to 2315).
- `first_alloc`: the buffer's allocation (2315 to 2347), or its refusal. `first_store`: the task goes to the buffer, the iterator to its place (2347 to 2380).
- `first_all`: all of them.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Bus.X64.BalanceCallees.TasksNext (Gives Bad)

public section

section
variable [Host] {k Sr : Nat} {c : Call} {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {xs : List (Nat × Nat × Nat)} {own0 : List (BitVec 64 × Nat)} {bs bg : BitVec 64 × Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {d0 : MachineData} {R : MachineState → Prop}

/-- **Before the buffer is there**: the first task is at `1144`, the iterator at `1392` has the others left. -/
structure FirstTask (c : Call) (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (xs : List (Nat × Nat × Nat)) (own0 : List (BitVec 64 × Nat)) (bs bg : BitVec 64 × Nat) (d0 : MachineData) (t : Nat × Nat × Nat) (m : MachineData) : Prop where
  stay : Stay c tkL ((balancePs c.m0, 288) :: own0) d0 m
  task : xs[0]? = some t ∧ TaskAt m.dmem (bf c.m0 1144) t
  iter : ItAt c shs gs xs bs bg 1392 1 m

theorem FirstTask.keep (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) {t : Nat × Nat × Nat} {m m' : MachineData} (h : FirstTask c shs gs xs own0 bs bg d0 t m) {L : List (Nat × Nat)} (hs : Stay c L ((balancePs c.m0, 288) :: own0) m m')
    (hc : clear L 1144 24 = true) (hc' : clear L 1392 152 = true) (hL : ((tkL ++ L).all fun r ↦ Nat.ble r.2 r.1 || tkL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : FirstTask c shs gs xs own0 bs bg d0 t m' :=
  ⟨⟨(h.stay.fr.trans hs.fr).mono hL, h.stay.own.trans hs.own⟩, ⟨h.task.1, h.task.2.keep (hs.eqs hc (by decide))⟩, h.iter.keep C hs (fun b hx ↦ List.mem_cons_of_mem _ hx) hc' (by decide)⟩

/-- **The first call of `next`** (2280 to 2281). -/
theorem first_next (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h0 : 0 < xs.length) {σ' : RtState} (hb : Body c σ' lines own0 0 st.data) (hdi : reg st.data .rdi = bf c.m0 1136) (hsi : reg st.data .rsi = bf c.m0 1392)
    (hi : ItAt c shs gs xs bs bg 1392 0 st.data) (hpc : st.pc = Host.addrOf (k + 2280)) (hs : Reaches s0 st)
    (cont : ∀ st2 t σ'', st2.pc = Host.addrOf (k + 2281) → Body c σ'' lines own0 0 st2.data → FirstTask c shs gs xs own0 bs bg st.data t st2.data → FW c st2.data 1136 1 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨k', hk'⟩ := C.next
  have oA : OneRegion tkA 2456 64 := one_of (by decide +kernel)
  let g := itG c.m0 st.data.dmem 0 []
  have hH : Here k c g tkA st := here_mk oA rfl hb hpc rfl (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [frP_eval oA rfl]; exact hdi
    · rw [frP_eval oA rfl]; exact hsi) fun _ hw ↦ absurd hw List.not_mem_nil
  refine tk_walk tkA_walk oA rfl hH hE hb (by omega) C.placed hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [tkALf, Bool.and_eq_true] at hlf
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlf
  obtain ⟨p1, p2, b1, t1, -⟩ := calls_leaf oA rfl hE hb (by omega) hl l1 (by decide)
  have q1 := (regIs_eval hl l2).trans (frP_eval oA rfl _)
  have q2 := (regIs_eval hl l3).trans (frP_eval oA rfl _)
  obtain ⟨it, j1, j2, j3, j4⟩ := hi.keep C t1 (fun b hx ↦ List.mem_cons_of_mem _ hx) (by decide) (by decide)
  refine b1.next (b := bs) (b' := bg) hk' hE (by omega) p1 q1 q2 (by decide) (by decide) (.inl (by decide)) j3 C.kappa C.fine C.pos C.memS C.memG C.ne j1.symm j2.symm C.sizeS C.sizeG hs1 fun σ2 st2 u1 u2 u3 _ u5 u6 ↦ ?_
  rcases gave_of (Nat.zero_le _) j1 j2 j4 u5 with ⟨e, -⟩ | ⟨t, g1, g2, g3, g4⟩
  · omega
  · exact cont st2 t σ2 (u1.trans p2) u2 ⟨⟨(t1.fr.trans u3.fr).mono (by decide), t1.own.trans u3.own⟩, ⟨g1, g3⟩, g4⟩ g2 u6

/-- **The number of tasks that the group's iterator has left** (2281 to 2315), in RCX. -/
theorem first_size (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) {σ' : RtState} (hb : Body c σ' lines own0 0 st.data) {t : Nat × Nat × Nat} (h : FirstTask c shs gs xs own0 bs bg d0 t st.data) (hw : FW c st.data 1136 1)
    (hpc : st.pc = Host.addrOf (k + 2281)) (hs : Reaches s0 st)
    (cont : ∀ st2 o, o ∈ [272, 2080] → st2.pc = Host.addrOf (k + 2315) → Body c σ' lines own0 0 st2.data → FirstTask c shs gs xs own0 bs bg d0 t st2.data → (reg st2.data .rcx).toNat < 2 ^ 40 → reg st2.data .rdx = bf c.m0 o → Reaches s0 st2 →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hfew := C.few
  obtain ⟨it, i1, i2, i3, i4⟩ := h.iter
  have oA : OneRegion tkB 2456 64 := one_of (by decide +kernel)
  let g := itG c.m0 st.data.dmem 1392 [1]
  have hH : Here k c g tkB st := here_mk oA rfl hb hpc rfl (fun _ hp ↦ absurd hp List.not_mem_nil) fun w hw' ↦ by
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact hw
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
      have hj := List.mem_range.mp hj
      simp only [Sym.eval]
      show WordAt _ (bf c.m0 (1392 + 8 * j)) 8 (itG _ _ _ _ (30 + j)).toNat
      rw [itG_word]
      exact hb.word hE (by omega) (by omega)
  have hwd := it_words i3 (w := fun j ↦ wordOf st.data.dmem (bf c.m0 (1392 + 8 * j)) 8) fun j hj ↦ by rw [bf_off]; exact hb.word hE (by omega) (by omega)
  have v : ∀ j, ((tkB.envAt k g st.data).vars (30 + j)).toNat = wordOf st.data.dmem (bf c.m0 (1392 + 8 * j)) 8 := fun j ↦ itG_word
  have hk0 : steps0 it < 2 ^ 40 := by
    have := steps0_le shs gs it
    rw [i4, List.length_drop] at this
    omega
  refine tk_walk tkB_walk oA rfl hH hE hb (by omega) C.placed hs fun lf st2 hlf hl hs2 ↦ ?_
  simp only [tkBLf, Bool.and_eq_true, Bool.or_eq_true] at hlf
  rcases hlf with (⟨l1, -⟩ | ⟨-, l1⟩) | ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩
  · have := has_eval l1 hl.2.1
    rw [none_eval (b := true) rfl] at this
    cases this
  · have := has_eval l1 hl.2.1
    rw [back_eval, v 18, hwd.1] at this
    cases this
  obtain ⟨b1, t1, -⟩ := still_leaf oA rfl hE hb (by omega) hl l2 (by decide)
  have hcx : (reg st2.data .rcx).toNat < 2 ^ 40 := by
    rcases l4 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [regIs_eval hl k2]
      simp only [Sym.eval]
      decide
    · have := has_eval k1 hl.2.1
      rw [front_eval, v 12, decide_eq_false_iff_not] at this
      rw [regIs_eval hl k2, sat_eval, v 10, hwd.2.2 this]
      exact hk0
  have hF := h.keep C t1 (by decide) (by decide) (by decide)
  rcases l3 with l3 | l3
  · exact cont st2 272 (by decide) (at_pc hl (beq_iff_eq.mp l1)) b1 hF hcx ((regIs_eval hl l3).trans (frP_eval oA rfl _)) hs2
  · exact cont st2 2080 (by decide) (at_pc hl (beq_iff_eq.mp l1)) b1 hF hcx ((regIs_eval hl l3).trans (frP_eval oA rfl _)) hs2

/-- **The buffer's allocation** (2315 to 2347), or its refusal. -/
theorem first_alloc (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) {σ' : RtState} (hb : Body c σ' lines own0 0 st.data) {t : Nat × Nat × Nat} (h : FirstTask c shs gs xs own0 bs bg d0 t st.data) {o : Nat} (ho : o ∈ [272, 2080])
    (hcx : (reg st.data .rcx).toNat < 2 ^ 40) (hdx : reg st.data .rdx = bf c.m0 o) (hpc : st.pc = Host.addrOf (k + 2315)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ st2 p cap σ'', st2.pc = Host.addrOf (k + 2347) → 0 < cap → 24 * cap < 2 ^ 63 → p.toNat % 8 = 0 → Body c σ'' lines ((p, 24 * cap) :: own0) 0 st2.data → FirstTask c shs gs xs own0 bs bg d0 t st2.data → reg st2.data .rbx = p →
      (reg st2.data .r12).toNat = cap → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have oA : OneRegion (tkC o) 2456 64 := one_of ((by decide +kernel : ∀ o ∈ [272, 2080], wordsOk (levTmpl 2315 [(.rcx, .var 18), (.rax, .var 19), (.rdx, frP o)] [] 2340) = true) o ho)
  have oD : OneRegion tkD 2456 64 := one_of (by decide +kernel)
  let g := itG c.m0 st.data.dmem 0 [reg st.data .rcx, reg st.data .rax]
  have hH : Here k c g (tkC o) st := here_mk oA rfl hb hpc rfl (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [Sym.eval]; rfl
    · simp only [Sym.eval]; rfl
    · rw [frP_eval oA rfl]; exact hdx) fun _ hw ↦ absurd hw List.not_mem_nil
  have hv : ((tkC o).envAt k g st.data).vars 18 = reg st.data .rcx := rfl
  have hsz := tsize_eval (env := (tkC o).envAt k g st.data) (by rw [hv]; exact hcx)
  rw [hv] at hsz
  refine tk_walk (tkC_walk o ho) oA rfl hH hE hb (by omega) C.placed hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [Bool.or_eq_true] at hlf
  rcases hlf with (l1 | l1) | l1
  · simp only [tkCCall, Bool.and_eq_true] at l1
    obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := l1
    refine rust_alloc_step (k := k) (B := tkD) (i := 2339) C.jobs C.alloc hE (by omega) hb oA oD rfl (by decide) hl hs1 l4 (by decide) l1 (beq_iff_eq.mp l2) (beq_iff_eq.mp l3) hsz (by omega) rfl (by decide +kernel) fun σ2 st2 g1 g2 g3 g4 g5 ↦ ?_
    have hbody : ∃ own', Body c σ2 lines own' 0 st2.data := g5.elim (fun q ↦ ⟨_, q.2.1⟩) fun q ↦ ⟨_, q.2.2.2⟩
    obtain ⟨own', hb2⟩ := hbody
    have hF := h.keep C (L := frOf tkCLim) ⟨g2, g3⟩ (by decide) (by decide) (by decide)
    refine tk_walk tkD_walk oD ((put_lt (by decide)).trans rfl) g1 hE hb2 (by omega) C.placed (.refl st2) fun lf3 st3 hlf3 hl3 r3 ↦ ?_
    have hs3 := g4.trans r3
    have hv2 : (Sym.var 20).eval (tkD.envAt k (put g 20 (reg st2.data .rax)) st2.data) = reg st2.data .rax := by
      simp only [Sym.eval]
      exact (put_same : put g 20 (reg st2.data .rax) 20 = _)
    simp only [Bool.or_eq_true] at hlf3
    rcases hlf3 with m | m
    · simp only [tkDNew, Bool.and_eq_true] at m
      obtain ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩ := m
      have hne := tested_eval m2 hl3.2.1
      rw [hv2] at hne
      have hne : reg st2.data .rax ≠ 0 := by simpa using hne
      rcases g5 with g5 | ⟨-, a1, -, a2⟩
      · exact absurd g5.1 hne
      obtain ⟨b3, t3, -⟩ := still_leaf oD ((put_lt (by decide)).trans rfl) hE a2 (by omega) hl3 m3 (by decide)
      have hcap : (reg st3.data .r12).toNat = max 4 ((reg st.data .rcx).toNat + 1) := by
        rw [regIs_eval hl3 m5]
        have hv3 : (tkD.envAt k (put g 20 (reg st2.data .rax)) st2.data).vars 18 = reg st.data .rcx := (put_lt (by decide) : put g 20 (reg st2.data .rax) 18 = g 18)
        rw [tcap_eval (by rw [hv3]; exact hcx), hv3]
      refine cont st3 (reg st2.data .rax) (max 4 ((reg st.data .rcx).toNat + 1)) σ2 (at_pc hl3 (beq_iff_eq.mp m1)) (by omega) (by omega) a1 b3
        (hF.keep C (L := frOf []) ⟨t3.fr, t3.own.sub fun b hx ↦ ?_⟩ (by decide) (by decide) (by decide)) ((regIs_eval hl3 m4).trans hv2) hcap hs3
      exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    · simp only [tkDNull, Bool.and_eq_true] at m
      obtain ⟨⟨m1, m2⟩, m3⟩ := m
      have h0 := tested_eval m2 hl3.2.1
      rw [hv2] at h0
      have h0 : reg st2.data .rax = 0 := by simpa using h0
      rcases g5 with g5 | g5
      · obtain ⟨p1, -⟩ := call_pc hl3 (beq_iff_eq.mp m1)
        refine .done _ (hR st3 (g5.2.2 st3 r3 (.inl ⟨p1, ?_⟩)))
        · rw [regIs_eval hl3 m3]
          simp only [Sym.eval]
          decide
      · exact absurd h0 g5.1
  · simp only [tkCZero, Bool.and_eq_true] at l1
    have h0 := tested_eval l1.1 hl.2.1
    have h0 : tsizeS.eval ((tkC o).envAt k g st.data) = 0 := by simpa using h0
    rw [h0] at hsz
    have hsz : 0 = 24 * max 4 ((reg st.data .rcx).toNat + 1) := hsz
    omega
  · simp only [tkCOver, Bool.and_eq_true] at l1
    have h0 := has_eval l1.1 hl.2.1
    have h1 := one_eval (env := (tkC o).envAt k g st.data) (by rw [hv]; exact hcx)
    rw [hv] at h1
    simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult, h1, BitVec.toNat_ofNat, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
    omega

/-- **The first task goes to the buffer, the iterator to its place** (2347 to 2380). -/
theorem first_store (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) {σ' : RtState} {t : Nat × Nat × Nat} {p : BitVec 64} {cap : Nat} (h0 : 0 < cap) (hcap : 24 * cap < 2 ^ 63) (h8 : p.toNat % 8 = 0)
    (hb : Body c σ' lines ((p, 24 * cap) :: own0) 0 st.data) (h : FirstTask c shs gs xs own0 bs bg d0 t st.data) (hbx : reg st.data .rbx = p) (h12 : (reg st.data .r12).toNat = cap) (hpc : st.pc = Host.addrOf (k + 2347)) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + 2380) → Col c xs own0 lines d0 1 (p, cap) st2.data → reg st2.data .rbx = p → ItAt c shs gs xs bs bg 272 1 st2.data → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨hx, ht⟩ := h.task
  have hi' : 0 < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨it, i1, i2, i3, i4⟩ := h.iter
  have hmem : (p, 24 * cap) ∈ (p, 24 * cap) :: own0 := List.mem_cons_self
  have hlive := ProverAsm.Whir.Open.own_live hb.call hmem
  have hwrap := hlive.2.1
  unfold NoWrap at hwrap
  simp only at hwrap
  have oA : SlotRegion tkE := ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩
  have e0 : off p (24 * 0) = p := BitVec.add_zero _
  let g := itG c.m0 st.data.dmem 1392 [off p (24 * 0), reg st.data .r12, BitVec.ofNat 64 t.1, BitVec.ofNat 64 t.2.1, BitVec.ofNat 64 t.2.2]
  have tw : ∀ {o v : Nat}, UsizeAt st.data.dmem (bf c.m0 o) v → WordAt st.data.dmem (bf c.m0 o) 8 (BitVec.ofNat 64 v).toNat := fun h ↦ by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt h
    rw [word_nat this]
    exact this
  have ht2 := ht.2.1
  have ht3 := ht.2.2
  rw [bf_off] at ht2 ht3
  have hb0 : (tkE.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := rfl
  have hb1 : (tkE.envAt k g st.data).base 1 = off p (24 * 0) := rfl
  have frE : ∀ o, (frP o).eval (tkE.envAt k g st.data) = bf c.m0 o := fun o ↦ by
    show (tkE.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
    exact ProverAsm.Whir.Open.frame_slot (n := 64) o
  have slE : (Sym.ptr 1 0).eval (tkE.envAt k g st.data) = p := by
    show (tkE.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1, e0]
    exact BitVec.add_zero _
  refine slot_walk (g := g) (b := (p, 24 * cap)) (i := 0) tkE_walk oA rfl hE hb (by omega) C.placed hs hmem (by simp only; omega) rfl hpc rfl (fun q hq ↦ ?_) (fun w hw ↦ ?_) (fun _ hp ↦ absurd hp List.not_mem_nil) fun lf st2 hlf hl hs2 K1 K2 K3 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [slE]; exact hbx
    · simp only [Sym.eval]; rfl
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      simp only [Sym.eval]
      match j, hj with
      | 0, _ => exact tw ht.1
      | 1, _ => exact tw ht2
      | 2, _ => exact tw ht3
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      simp only [Sym.eval]
      show WordAt _ (bf c.m0 (1392 + 8 * j)) 8 (itG _ _ _ _ (30 + j)).toNat
      rw [itG_word]
      exact hb.word hE (by omega) (by omega)
  simp only [tkELf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, l9⟩, l10⟩, l11⟩ := hlf
  obtain ⟨b1, f1, o1, -⟩ := K1 _ _ l2 (by decide)
  simp only [wordsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at l10 l11
  have hslot : ∀ q, InRange (off p (24 * 0)) 24 q → InRange p (24 * cap) q := fun q hq ↦ by rw [e0] at hq; exact Nat.lt_of_lt_of_le hq (by omega)
  have hnd := ProverAsm.Whir.Open.own_nodup hb.call
  have t1 : Stay c (frOf tkELim) ((balancePs c.m0, 288) :: own0) st.data st2.data := by
    refine ⟨f1, fun b hx q hq ↦ o1 q (fun hst ↦ ?_) fun hsl ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hE.home.stk_blocks hst ⟨_, List.mem_cons_self, hq⟩
      · exact hb.call.own_stk hE.home (List.mem_cons_of_mem _ hx) hq hst
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hb.call.own_ps hE.home hmem (hslot q hsl) hq
      · have e := ProverAsm.Whir.Open.own_eq hb.call (List.mem_cons_of_mem _ hx) hmem hq (hslot q hsl)
        exact (List.nodup_cons.mp hnd).1 (e ▸ hx)
  have us : ∀ {o v : Nat} {s : Sym}, hasWord tkE lf.S 1 o s = true → s.eval (tkE.envAt k g st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → UsizeAt st2.data.dmem (off (off p (24 * 0)) o) v := fun h1 h2 h3 ↦ by
    have := K3 _ _ h1
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3] at this
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt this h3
  have hnew : TaskAt st2.data.dmem (off p (24 * 0)) t := by
    refine ⟨?_, us l11.2.1 (by simp only [Sym.eval]; rfl) ht.2.1.1, us l11.2.2 (by simp only [Sym.eval]; rfl) ht.2.2.1⟩
    have := us l11.1 (v := t.1) (by simp only [Sym.eval]; rfl) ht.1.1
    rwa [show off (off p (24 * 0)) 0 = off p (24 * 0) from BitVec.add_zero _] at this
  have hmove : Moved st.data.dmem st2.data.dmem (bf c.m0 1392) (bf c.m0 272) 152 := moved_words fun j hj ↦ by
    have hj' : j < 19 := by omega
    refine ⟨_, by rw [bf_off]; exact hb.word hE (by omega) (by omega), ?_⟩
    have := K2 (272 + 8 * j) (.var (30 + j)) (by
      have := List.all_eq_true.mp l9 (280 + 8 * j, .var (30 + j)) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩)
      rw [show 272 + 8 * j + 8 = 280 + 8 * j by omega]
      exact this)
    rw [bf_off]
    simp only [Sym.eval] at this
    rw [← itG_word (m0 := c.m0) (vs := [off p (24 * 0), reg st.data .r12, BitVec.ofNat 64 t.1, BitVec.ofNat 64 t.2.1, BitVec.ofNat 64 t.2.2])]
    exact this
  refine cont st2 (at_pc hl (beq_iff_eq.mp l1)) ?_ ((regIs_eval hl l3).trans slE) ⟨it, i1, i2, TasksItAt.move i3 hmove ?_ ?_, i4⟩ hs2
  · exact {
      body := ⟨σ', by rw [vb, ite_eq_right (by simp only; omega)]; exact b1⟩
      stay := ⟨(h.stay.fr.trans t1.fr).mono (by decide), h.stay.own.trans t1.own⟩
      len := ⟨Nat.zero_lt_one, h0, hi'⟩
      buf := ⟨hlive.2.2.1, h8, hcap⟩
      done := fun j t' hj hx' ↦ by
        obtain rfl : j = 0 := by omega
        rw [hx] at hx'
        obtain rfl := Option.some.inj hx'
        exact hnew
      cap := by
        have := K2 248 (.var 19) l10.1
        simp only [Sym.eval] at this
        have e : ((tkE.envAt k g st.data).vars 19).toNat = cap := h12
        rw [e] at this
        exact this
      ptr := by
        have := K2 256 (.ptr 1 0) l10.2.1
        rw [slE] at this
        exact this
      count := by
        have := K2 264 (.lit 1) l10.2.2
        simp only [Sym.eval] at this
        exact this
      rbp := by rw [regIs_eval hl l4]; rfl
      r12 := (regIs_eval hl l5).trans (frE _)
      r13 := (regIs_eval hl l6).trans (frE _)
      r14 := by rw [regIs_eval hl l7]; rfl
      r15 := (regIs_eval hl l8).trans (frE _) }
  · rw [i1]; exact t1.held (.inr ⟨bs, List.mem_cons_of_mem _ C.memS, rfl, C.sizeS⟩)
  · rw [i2]; exact t1.held (.inr ⟨bg, List.mem_cons_of_mem _ C.memG, rfl, C.sizeG⟩)

/-- **From the first call of `next` to the end of the loop** (2280 to 2431), or a refused allocation. -/
theorem collect_all (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h0 : 0 < xs.length) {σ' : RtState} (hb : Body c σ' lines own0 0 st.data) (hdi : reg st.data .rdi = bf c.m0 1136) (hsi : reg st.data .rsi = bf c.m0 1392)
    (hi : ItAt c shs gs xs bs bg 1392 0 st.data) (hpc : st.pc = Host.addrOf (k + 2280)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = Host.addrOf (k + 2431) ∧ (∃ ts, Collected c xs own0 lines st.data ts st2.data) ∧ Reaches s0 st2) ∨ BalanceRefused k s0 st2) st := by
  refine first_next C h0 hb hdi hsi hi hpc hs fun st1 t σ1 p1 b1 f1 w1 s1 ↦ ?_
  refine first_size C b1 f1 w1 p1 s1 fun st2 o ho p2 b2 f2 x2 d2 s2 ↦ ?_
  refine first_alloc C b2 f2 ho x2 d2 p2 s2 (fun _ hx ↦ .inr hx) fun st3 p cap σ3 p3 c0 c1 c2 b3 f3 x3 r3 s3 ↦ ?_
  exact first_store C c0 c1 c2 b3 f3 x3 r3 p3 s3 fun st4 p4 h4 x4 i4 s4 ↦ loop_all C _ _ _ st4 rfl h4 x4 i4 p4 s4

end

#guard_axioms collect_all

end

end ProverAsm.Bus.X64.Balance.CutState
