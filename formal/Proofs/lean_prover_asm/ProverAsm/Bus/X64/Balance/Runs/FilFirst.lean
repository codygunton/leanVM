module

public import ProverAsm.Bus.X64.Balance.Runs.FilKit
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A group's first block in `leaf::prove_balance` (directives 1884 to 1991)

`First`: `filled`'s buffer `x` is there. `fil_alloc`, `fil_one`: to it from the sorted pointers (1884) and from the only pointer (1893). `clone_first`: the clone of the first sorted block is `filled`, and the code is at the first window (1991) or at the end (1958).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt filledOf filledOf_length filledOf_take_one)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- **`filled`'s first buffer** `x`, of one block (directive 1904). R15 is the first sorted block. -/
structure First [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps : BitVec 64 × Nat) (x : BitVec 64) (m : MachineData) : Prop where
  held : Held c bs buf own1 lines d1 js ps [(x, 88)] m
  ok : x ≠ 0 ∧ x.toNat % 8 = 0
  count : FW c m 608 js.length
  r15 : reg m .r15 = blkPtr buf js 0
  rbx : reg m .rbx = x

/-- **`filled` is the model's group** (directive 1958). -/
structure Made [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  fil : Fil c bs buf own1 lines d1 js ps fb ft (filledOf (blksOf bs js)) [] m

end

public section

theorem malloc1886 : (1886, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel
theorem malloc1896 : (1896, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel
theorem alloc1923 : (1923, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {σ' : RtState} {js : List Nat} {sh : Nat × Nat} {x : BitVec 64}
  {R : MachineState → Prop}

/-- **`filled`'s first buffer**, after the sort (1884 to 1904), or a refused allocation. -/
theorem fil_alloc (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : Sorted1 c bs buf own1 lines d1 sh js ps st.data) (hpc : st.pc = Host.addrOf (k + 1884)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ x st', First c bs buf own1 lines d1 js ps x st'.data → st'.pc = Host.addrOf (k + 1904) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hlen := h.at_.len
  rw [List.length_map] at hlen
  have W : Walk k c _ _ _ _ flA _ _ := walkG malloc_sym (l := "malloc") (i := 1884) (rsN := []) (regs := []) (words := []) (ret := 1887) (al := []) (os := []) (vs := [gotAddr "malloc"]) hE C.placed (by omega) hb hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil trivial trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go flA_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flALf, Bool.and_eq_true] at hlf
  obtain ⟨p1, p2, b1, t1, -⟩ := W.calls hl hlf.1 (by decide)
  refine b1.malloc C.jobs C.malloc hE (by omega) p1 p2 malloc1886 (n := 88) (by rw [regIs_eval hl hlf.2]; rfl) (by decide) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
  have t12 := t1.more t2 (fun _ h ↦ h) (by decide)
  have w0 : WordAt st2.data.dmem ps.1 8 (blkPtr buf js 0).toNat := by
    have h1 := ptrs_get (buf := buf) (js := js) (i := 0) h.at_.ptrs hlen.1
    have := ((t12.held (.inr ⟨_, List.mem_cons_of_mem _ h.at_.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ps.1 (8 * ps.2)).sub (o := 8 * 0) (k := 8) (by omega)).wordAt h1
    rwa [Nat.mul_zero, off_zero] at this
  refine alloc_walk (σ2 := σ2) flB_walk (fun own' ho hb' ↦ walkR (i := 1887) (rsN := [(19, 8)]) (regs := [(.rax, .var 18)]) (words := [Whir.Rec.Kit.fw 160 (.ptr 1 0), ⟨1, 0, 8, .var 20⟩]) (ret := 3904) (al := []) (os := []) (vs := [reg st2.data .rax, ps.1, blkPtr buf js 0]) hE C.placed (by omega) hb' p3
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact partOf_head (ho _ h.at_.fits) (Nat.zero_lt_succ 7) (by omega)) (List.pairwise_singleton _ _) ⟨rv rfl, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, pw (t12.fw h.ptr (by decide) (by decide)) (BitVec.add_zero _)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv (by rw [show adr c _ 1 0 = ps.1 from off_zero _]; exact w0)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)) rfl b2 g2 s2 hR fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
  simp only [flBq, atStill, Bool.and_eq_true] at hlf3
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hlf3
  obtain ⟨b3, t3, -⟩ := W3.still hl3 q2 (by decide)
  have t := t12.more t3 (sub_cons [_] _) (by decide)
  exact cont _ st3 ⟨h.at_.held b3 t (by decide) h.range h.nodup (t.fw h.cap (by decide) (by decide)) (t.fw h.ptr (by decide) (by decide)), ⟨g3, g4⟩, t.fw h.count (by decide) (by decide), (regIs_eval hl3 q4).trans var_eval, (regIs_eval hl3 q3).trans var_eval⟩ (at_pc hl3 (beq_iff_eq.mp q1)) hs3

/-- **`filled`'s first buffer**, where the group has one block only (1893 to 1904), or a refused allocation. -/
theorem fil_one {j : Nat} (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : CollOne c bs buf own1 lines d1 sh j ps st.data) (hpc : st.pc = Host.addrOf (k + 1893)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ x st', First c bs buf own1 lines d1 [j] ps x st'.data → st'.pc = Host.addrOf (k + 1904) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hat := h.at_
  rw [h.one] at hat
  have W : Walk k c _ _ _ _ flC _ _ := walkG malloc_sym (l := "malloc") (i := 1893) (rsN := []) (regs := [(.rax, .var 19)]) (words := []) (ret := 1897) (al := []) (os := []) (vs := [gotAddr "malloc", ps.1]) hE C.placed (by omega) hb hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil ⟨rv h.rax, trivial⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go flC_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flCLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlf
  obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl l1 (by decide)
  have w160 := W.word hl l3 (by decide) (Nat.zero_le _)
  ev at w160
  refine b1.malloc C.jobs C.malloc hE (by omega) p1 p2 malloc1896 (n := 88) (by rw [regIs_eval hl l2]; rfl) (by decide) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
  refine alloc_walk (σ2 := σ2) flD_walk (fun own' _ hb' ↦ walkL (i := 1897) (regs := [(.rax, .var 18)]) (words := []) (ret := 3904) (vs := [reg st2.data .rax]) hE C.placed (by omega) hb' p3 ⟨rv rfl, trivial⟩ trivial) rfl b2 g2 s2 hR fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
  simp only [flDq, atStill, Bool.and_eq_true] at hlf3
  obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hlf3
  obtain ⟨b3, t3, r3⟩ := W3.still hl3 q2 (by decide)
  have w96 := W3.word hl3 q4 (by decide) (Nat.zero_le _)
  have w608 := W3.word hl3 q5 (by decide) (Nat.zero_le _)
  ev at w96 w608
  have t : Stay c gcL ((balancePs c.m0, 288) :: (vb 8 ps ++ own1)) st.data st3.data := ((⟨t1.fr.mono (by decide), t1.own⟩ : Stay c gcL _ _ _).more t2 (fun _ h ↦ h) (by decide)).more t3 (sub_cons [_] _) (by decide)
  refine cont _ st3 ⟨hat.held b3 t (by decide) (fun i hi ↦ by obtain rfl := List.mem_singleton.mp hi; exact h.range) (List.nodup_singleton _) (by rw [h.cap]; exact w96) (t3.fw (t2.fw w160 (by decide) (by decide)) (by decide) (by decide)), ⟨g3, g4⟩, w608, ?_, (regIs_eval hl3 q3).trans var_eval⟩ (at_pc hl3 (beq_iff_eq.mp q1)) hs3
  exact (r3 _ (by simp)).trans ((r2 _ rfl).trans ((r1 _ (by simp)).trans h.r15))

/-- **The clone of the first block is written** to `x` (the leaves of `flE` and `flH`): its terms are in the buffer `q`. -/
theorem clone_done {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st2 : MachineState} {tpS : Sym} {b : LeafBlock} {a : BitVec 64} {q tb : BitVec 64 × Nat} (W : Walk k c (vb 48 q ++ ([(x, 88)] ++ (vb 8 ps ++ own1))) σ' lines [(a, 88), (x, 88)] A g st)
    (hl : lf.Holds (A.envAt k g st.data) k st2) (h : cloneLf A tpS lf = true) (hH : Held c bs buf own1 lines d1 js ps (vb 48 q ++ [(x, 88)]) st.data) (hx : x ≠ 0 ∧ x.toNat % 8 = 0) (hS : SrcAt st.data.dmem own1 a tb b) (hb : b = (blksOf bs js).getD 0 default) (hc : FW c st.data 608 js.length)
    (hq : q.2 = b.terms.size ∧ q.1 ≠ 0 ∧ q.1.toNat % 8 = 0) (ht : TermsIn st.data.dmem q.1 b.terms) (e : tpS.eval (A.envAt k g st.data) = q.1) (g21 : g 21 = BitVec.ofNat 64 b.terms.size) (g22 : g 22 = BitVec.ofNat 64 b.side) (g23 : g 23 = BitVec.ofNat 64 b.offset)
    (g24 : g 24 = BitVec.ofNat 64 b.kappa) (g25 : g 25 = BitVec.ofNat 64 b.rows) (g26 : g 26 = BitVec.ofNat 64 (limbW b.constPart 0)) (g27 : g 27 = BitVec.ofNat 64 (limbW b.constPart 1)) (g28 : g 28 = BitVec.ofNat 64 (limbW b.constPart 2)) (g29 : g 29 = ps.1)
    (g30 : g 30 = BitVec.ofNat 64 js.length) (hs : Reaches s0 st2)
    (win : ∀ fb ft st', Win c bs buf own1 lines d1 js ps fb ft 0 [] st'.data → st'.pc = Host.addrOf (k + 1991) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (made : ∀ fb ft st', Made c bs buf own1 lines d1 js ps fb ft st'.data → st'.pc = Host.addrOf (k + 1958) → Reaches s0 st' → Eventually (step1 Host.exe) R st') (few : js.length < 2 ^ 64) : Eventually (step1 Host.exe) R st2 := by
  have hbd := lb_bounds hS.at_
  have hlen := hH.len
  have hL1 : 0 < (blksOf bs js).length := by rw [blksOf_length]; exact hlen.1
  simp only [cloneLf, lbWords, wordsIn, frsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨l1, v0, v8, v16, v24, v32, v40, v48, v56, v64, v72⟩, l3⟩, f104, f2080, f2088, f2096⟩, hstop⟩ := h
  have hnd := ProverAsm.Whir.Open.own_nodup W.body.call
  have hxm : (x, 88) ∈ vb 48 q ++ ([(x, 88)] ++ (vb 8 ps ++ own1)) := List.mem_append_right _ List.mem_cons_self
  have hne : ∀ b' ∈ vb 48 q ++ (vb 8 ps ++ own1), b' ∈ vb 48 q ++ ([(x, 88)] ++ (vb 8 ps ++ own1)) ∧ b' ≠ (x, 88) := fun b' hb' ↦ by
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
    rcases List.mem_append.mp hb' with h | h
    · exact ⟨List.mem_append_left _ h, n3 b' h _ List.mem_cons_self⟩
    · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ h), fun e ↦ (List.nodup_cons.mp n2).1 (e ▸ h)⟩
  obtain ⟨b2, t2, -, -⟩ := W.wrote (p := x) (N := 88) (x := x) (n := 88) (j := 1) hl l1 (by decide) rfl hxm (by decide) (off_zero _).symm (by decide)
  have t2 := t2 _ hne
  have wd : ∀ {o : Nat} {v : Sym}, hasWord A lf.S 2 o v = true → WordAt st2.data.dmem (off x o) 8 (v.eval (A.envAt k g st.data)).toNat := fun h ↦ W.word hl h (by omega) (Nat.le_refl 2)
  have wf : ∀ {o : Nat} {v : Sym}, frIs A o v lf = true → FW c st2.data o (v.eval (A.envAt k g st.data)).toNat := fun h ↦ W.word hl h (by omega) (Nat.zero_le _)
  have w0 := wd v0
  have w8 := wd v8
  have w16 := wd v16
  have w24 := wd v24
  have w32 := wd v32
  have w40 := wd v40
  have w48 := wd v48
  have w56 := wd v56
  have w64 := wd v64
  have w72 := wd v72
  have z104 := wf f104
  have z2080 := wf f2080
  have z2088 := wf f2088
  have z2096 := wf f2096
  rw [var_eval, env_vars, g21] at w0 w16
  rw [var_eval, env_vars, g22] at w24
  rw [var_eval, env_vars, g23] at w32
  rw [var_eval, env_vars, g24] at w40
  rw [var_eval, env_vars, g25] at w48
  rw [var_eval, env_vars, g26] at w56
  rw [var_eval, env_vars, g27] at w64
  rw [var_eval, env_vars, g28] at w72
  rw [var_eval, env_vars, g29] at z104
  rw [W.ptr0 (i := 1)] at z2088
  rw [e] at w8
  rw [off_zero] at w0
  have h80 : BytesAt st2.data.dmem (off x 80) [if b.onto then 1 else 0] := by
    rw [hS.onto]
    refine one_byte ?_
    have hz : ontoS.eval (A.envAt k g st.data) = 0 := onto_zero (b := b) (p := tb.1) (by rw [W.base (i := 0)]; exact hS.at_) hS.onto
    have := W.byte hl l3 (by decide) (by rw [W.regions]; exact (by decide : 80 < 88))
    rw [show adr c [(a, 88), (x, 88)] 2 80 = off x 80 from rfl] at this
    rw [this]
    have e1 : (Sym.un .trunc .W8 ontoS).eval (A.envAt k g st.data) = UnOp.apply .trunc .W8 (ontoS.eval (A.envAt k g st.data)) := by simp only [Sym.eval]
    rw [e1, hz]
    decide
  have hq2 : 48 * b.terms.size < 2 ^ 61 := by
    by_cases h0 : q.2 = 0
    · rw [← hq.1, h0]; decide
    · have := (ProverAsm.Whir.Open.own_live W.body.call (List.mem_append_left _ (vb_mem (k := 48) h0))).2.2.2.1
      simp only at this
      omega
  have ht2 : TermsIn st2.data.dmem q.1 b.terms := ht.move (Eqs.moved (t2.held (held_vb (b := q) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)) (Nat.le_of_eq hq.1.symm))))
  have hlb : LeafBlockAt st2.data.dmem x q.1 b := lb_of_words (uw w0 hbd.1) (by omega) (Nat.le_refl _) hq.2 w8 (uw w16 hbd.1) (uw w24 hbd.2.1) (uw w32 hbd.2.2.1) (uw w40 hbd.2.2.2.1) (uw w48 hbd.2.2.2.2)
    (fun i hi ↦ match i, hi with | 0, _ => uw w56 (limbW_lt _ _) | 1, _ => uw w64 (limbW_lt _ _) | 2, _ => uw w72 (limbW_lt _ _)) h80 ht2
  have hperm : ([] ++ lbBlocks (x, 1) (setAt (fun _ ↦ q) 0 q) 1 ++ (vb 8 ps ++ own1)).Perm (vb 48 q ++ ([(x, 88)] ++ (vb 8 ps ++ own1))) := by
    have e0 : lbBlocks (x, 1) (fun _ ↦ q) 0 = [(x, 88)] := rfl
    have := (lbBlocks_push (fb := (x, 1)) (ft := fun _ ↦ q) (n := 0) (q := q)).append_right (vb 8 ps ++ own1)
    rwa [e0, List.append_assoc] at this
  have b2' := b2.perm hperm
  have hFil : Fil c bs buf own1 lines d1 js ps (x, 1) (setAt (fun _ ↦ q) 0 q) [b] [] st2.data := by
    refine ⟨hH.keep b2' ⟨t2.fr, t2.own.sub (sub_cons _ _)⟩ (by decide) (by decide), ⟨vecOf_words z2080 z2088 z2096 (Nat.le_refl _) (by decide : 1 < 2 ^ 63) hx, (ProverAsm.Whir.Open.own_live b2.call hxm).2.1, fun j hj ↦ ?_⟩, Nat.zero_lt_one⟩
    obtain rfl : j = 0 := by simpa using hj
    rw [Nat.mul_zero, off_zero, setAt_same, hq.1]
    exact ⟨hlb, uw w0 hbd.1, Nat.le_refl _⟩
  have z608 := t2.fw hc (by decide) (by decide)
  have e1 : (filledOf (blksOf bs js)).take 1 = [b] := by rw [filledOf_take_one hL1, hb]
  simp only [ne01, Bool.or_eq_true, Bool.and_eq_true] at hstop
  rcases hstop with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · have h1 := ne_true (has_eval m2 hl.2.1)
    rw [var_eval, env_vars, g30] at h1
    have h1 : js.length ≠ 1 := fun e ↦ h1 (by rw [e]; rfl)
    exact win (x, 1) _ st2 ⟨by rw [Nat.zero_add, e1]; exact hFil, by omega, by rw [Nat.mul_zero, off_zero]; exact z104, z608⟩ (at_pc hl (beq_iff_eq.mp m1)) hs
  · have h1 := ne_false (has_eval m2 hl.2.1)
    rw [var_eval, env_vars, g30] at h1
    have h1 := congrArg BitVec.toNat h1
    rw [nat64 few] at h1
    have h1 : js.length = 1 := h1
    have e2 : filledOf (blksOf bs js) = [b] := by rw [← e1, List.take_of_length_le (by rw [filledOf_length, blksOf_length]; omega)]
    exact made (x, 1) _ st2 ⟨by rw [e2]; exact hFil⟩ (at_pc hl (beq_iff_eq.mp m1)) hs

/-- **The clone of the first sorted block is `filled`** (1904 to 1991, or to 1958 where it is the only one), or a refused allocation. -/
theorem clone_first (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (h : First c bs buf own1 lines d1 js ps x st.data) (few : js.length < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 1904)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (win : ∀ fb ft st', Win c bs buf own1 lines d1 js ps fb ft 0 [] st'.data → st'.pc = Host.addrOf (k + 1991) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (made : ∀ fb ft st', Made c bs buf own1 lines d1 js ps fb ft st'.data → st'.pc = Host.addrOf (k + 1958) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have h0 := h.held.len.1
  obtain ⟨σ1, hb⟩ := h.held.body
  have hA := h.held.src S C h0
  obtain ⟨b, eb⟩ : ∃ b, b = (blksOf bs js).getD 0 default := ⟨_, rfl⟩
  obtain ⟨tb, etb⟩ : ∃ tb, tb = T (js.getD 0 0) := ⟨_, rfl⟩
  rw [← eb, ← etb] at hA
  obtain ⟨a, ea⟩ : ∃ a, a = blkPtr buf js 0 := ⟨_, rfl⟩
  rw [← ea] at hA
  have h15 := h.r15
  rw [← ea] at h15
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := lb_words hA.at_
  have hbd := lb_bounds hA.at_
  have hxm : (x, 88) ∈ [(x, 88)] ++ (vb 8 ps ++ own1) := List.mem_cons_self
  have hxn : ∀ y ∈ own1, y ∈ [(x, 88)] ++ (vb 8 ps ++ own1) ∧ y ≠ (x, 88) := fun y hy ↦ ⟨List.mem_cons_of_mem _ (List.mem_append_right (vb 8 ps) hy), fun e ↦ (List.nodup_cons.mp (ProverAsm.Whir.Open.own_nodup hb.call)).1 (e ▸ List.mem_append_right (vb 8 ps) hy)⟩
  have hap : Apart a 88 x 88 := by
    have := hA.part.apart hb hxn hxm (o := 0) (n := 88) (by decide) (Nat.le_refl 88)
    rwa [off_zero] at this
  have W : Walk k c _ _ _ _ flE _ _ := walkR (i := 1904) (rsN := [(18, 88), (19, 88)]) (regs := [(.r15, .ptr 1 0), (.rbx, .ptr 2 0)]) (words := [⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩, ⟨1, 56, 8, .var 26⟩, ⟨1, 64, 8, .var 27⟩, ⟨1, 72, 8, .var 28⟩, Whir.Rec.Kit.fw 160 (.var 29), Whir.Rec.Kit.fw 608 (.var 30)]) (ret := 1924) (al := []) (os := [272, 1392]) (vs := [a, x, tb.1, BitVec.ofNat 64 b.terms.size, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 (limbW b.constPart 2), ps.1, BitVec.ofNat 64 js.length])
    hE C.placed (by omega) hb hpc
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (hA.mono fun y hy ↦ (hxn y hy).1).part
      · obtain rfl := List.mem_singleton.mp hr
        exact partOf_head hxm (Nat.zero_lt_succ 87) (Nat.le_refl _))
    (List.pairwise_cons.mpr ⟨fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hap, List.pairwise_singleton _ _⟩)
    ⟨h15.trans (BitVec.add_zero _).symm, h.rbx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨⟨rfl, by decide, (by decide : 1 ≤ 2), wv v1⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v2⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v3⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v4⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v5⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v6⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v7⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v8⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv v9⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.held.ptr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.count)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (by decide)
  have en : (Sym.var 21).eval (flE.envAt k (pG c.m0 [a, x, tb.1, BitVec.ofNat 64 b.terms.size, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 (limbW b.constPart 2), ps.1, BitVec.ofNat 64 js.length]) st.data) = BitVec.ofNat 64 b.terms.size := var_eval
  refine W.go flE_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flELf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨l0, l1⟩ | ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩
  · -- No terms.
    have hz := of_decide_eq_false (tested_eval l0 hl.2.1)
    rw [en] at hz
    have hz : b.terms.size = 0 := by
      have := congrArg BitVec.toNat (not_not.mp hz)
      rwa [nat64 hbd.1] at this
    exact clone_done (q := (8#64, 0)) W hl l1 h.held h.ok hA eb h.count ⟨hz.symm, by decide, by decide⟩ (fun t ht ↦ absurd ht (by omega)) (by simp only [Sym.eval]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs1 win made few
  · -- The terms' buffer.
    have hz := of_decide_eq_true (tested_eval l0 hl.2.1)
    rw [en] at hz
    have hz : 0 < b.terms.size := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    obtain ⟨p1, p2, b1, t1, -⟩ := W.calls hl l1 (by decide)
    simp only [regsAre, frsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at l2 l3
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := l2
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := l3
    have hle := hA.le
    have htm : (tb.1, 48 * tb.2) ∈ [(x, 88)] ++ (vb 8 ps ++ own1) := (hxn _ (hA.held _ (vb_mem (by omega)))).1
    have hlt := (ProverAsm.Whir.Open.own_live hb.call htm).2.2.2.1
    simp only at hlt
    refine b1.rustAlloc C.jobs hL.alloc hE (by omega) p1 p2 alloc1923 (n := 48 * b.terms.size) (by rw [regIs_eval hl e1, x48_eval en]; exact nat64 (by omega)) (by rw [regIs_eval hl e2]; rfl) (by omega) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
    have t12 := t1.more t2 (fun _ h ↦ h) (by decide)
    refine alloc_walk (σ2 := σ2) flF_walk (fun own' _ hb' ↦ walkL (i := 1924) (regs := [(.rax, .var 18)]) (words := []) (ret := 4556) (vs := [reg st2.data .rax]) hE C.placed (by omega) hb' p3 ⟨rv rfl, trivial⟩ trivial) rfl b2 g2 s2 hR fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
    simp only [flFq, atStill, Bool.and_eq_true] at hlf3
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hlf3
    obtain ⟨b3, t3, r3⟩ := W3.still hl3 q2 (by decide)
    obtain ⟨y, ey⟩ : ∃ y, y = reg st2.data .rax := ⟨_, rfl⟩
    have q3 := (regIs_eval hl3 q3).trans var_eval
    have q4 := (regIs_eval hl3 q4).trans var_eval
    have g3' : y ≠ 0 := by rw [ey]; exact g3
    have g4' : y.toNat % 8 = 0 := by rw [ey]; exact g4
    have t13 := t12.more t3 (sub_cons [_] _) (by decide)
    have r13 : ∀ r ∈ [Reg64.rbx, .r15, .rbp, .r12, .r13], reg st3.data r = reg st1.data r := fun r hr ↦ (r3 r hr).trans (r2 r (by revert r; decide))
    have q3 : reg st3.data .rax = y := q3.trans ey.symm
    have q4 : reg st3.data .r14 = y := q4.trans ey.symm
    rw [← ey] at b3 t3
    have hsrc : TermsIn st3.data.dmem tb.1 b.terms := TermsIn.move hA.at_.1.2 (Eqs.moved (t13.held (.inr ⟨_, List.mem_cons_of_mem _ htm, rfl, by omega⟩)))
    refine copy_terms C hL flG_walk1 (by decide) b3 (p := tb.1) (N := tb.2) htm hle hz q3 ((r13 _ (by simp)).trans ((regIs_eval hl e5).trans var_eval)) ((r13 _ (by simp)).trans ((regIs_eval hl e6).trans (x48_eval en))) hsrc (at_pc hl3 (beq_iff_eq.mp q1)) hs3 fun st4 p4 b4 t4 r4 ht4 s4 ↦ ?_
    have t := t13.more t4 (fun _ h ↦ h) (by decide)
    have evb : vb 48 (y, b.terms.size) = [(y, 48 * b.terms.size)] := vb_pos (by simp only; omega)
    have b4' : Body c σ2 lines (vb 48 (y, b.terms.size) ++ ([(x, 88)] ++ (vb 8 ps ++ own1))) 0 st4.data := by rw [evb]; exact b4
    have hH4 : Held c bs buf own1 lines d1 js ps (vb 48 (y, b.terms.size) ++ [(x, 88)]) st4.data := h.held.keep (by rw [List.append_assoc]; exact b4') ⟨t.fr, t.own.sub (sub_cons [_] _)⟩ (by decide) (by decide)
    have hA4 := hH4.src S C h0
    rw [← eb, ← etb, ← ea] at hA4
    have fr4 : ∀ {o v : Nat}, FW c st1.data o v → o + 8 ≤ 2528 → FW c st4.data o v := fun hw ho ↦ t4.fw (t3.fw (t2.fw hw rfl ho) rfl ho) rfl ho
    have w1 := fr4 (W.word hl f1 (by decide) (Nat.zero_le _)) (by decide)
    have w2 := fr4 (W.word hl f2 (by decide) (Nat.zero_le _)) (by decide)
    have w3 := fr4 (W.word hl f3 (by decide) (Nat.zero_le _)) (by decide)
    have w4 := fr4 (W.word hl f4 (by decide) (Nat.zero_le _)) (by decide)
    have w5 := fr4 (W.word hl f5 (by decide) (Nat.zero_le _)) (by decide)
    have w6 := fr4 (W.word hl f6 (by decide) (Nat.zero_le _)) (by decide)
    have w7 := fr4 (W.word hl f7 (by decide) (Nat.zero_le _)) (by decide)
    have w8 := fr4 (W.word hl f8 (by decide) (Nat.zero_le _)) (by decide)
    rw [var_eval] at w1 w2 w3 w4 w5 w6 w7 w8
    have up : ∀ y' ∈ [(x, 88)] ++ (vb 8 ps ++ own1), y' ∈ vb 48 (y, b.terms.size) ++ ([(x, 88)] ++ (vb 8 ps ++ own1)) := fun _ h ↦ List.mem_append_right _ h
    have W5 : Walk k c _ _ _ _ flH _ _ := walkR (i := 1931) (rsN := [(18, 88), (19, 88)]) (regs := [(.r15, .ptr 1 0), (.rbx, .ptr 2 0), (.r13, .var 21), (.r14, .var 20)]) (words := [Whir.Rec.Kit.fw 64 (.var 21), Whir.Rec.Kit.fw 72 (.var 22), Whir.Rec.Kit.fw 80 (.var 23), Whir.Rec.Kit.fw 88 (.var 24), Whir.Rec.Kit.fw 16 (.var 25), Whir.Rec.Kit.fw 272 (.var 26), Whir.Rec.Kit.fw 280 (.var 27), Whir.Rec.Kit.fw 288 (.var 28), Whir.Rec.Kit.fw 160 (.var 29), Whir.Rec.Kit.fw 608 (.var 30)]) (ret := 0) (al := []) (os := [272, 1392]) (vs := [a, x, y, BitVec.ofNat 64 b.terms.size, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 (limbW b.constPart 2), ps.1, BitVec.ofNat 64 js.length])
      hE C.placed (by omega) b4' p4
      (fun r hr ↦ by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hA.mono fun y hy ↦ up _ (hxn y hy).1).part
        · obtain rfl := List.mem_singleton.mp hr
          exact partOf_head (up _ hxm) (Nat.zero_lt_succ 87) (Nat.le_refl _))
      (List.pairwise_cons.mpr ⟨fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hap, List.pairwise_singleton _ _⟩)
      ⟨(r4 _ (by simp)).trans ((r13 _ (by simp)).trans ((regIs_eval hl e4).trans (W.ptr0 (i := 0)))) |>.trans (BitVec.add_zero _).symm, (r4 _ (by simp)).trans ((r13 _ (by simp)).trans ((regIs_eval hl e3).trans (W.ptr0 (i := 1)))) |>.trans (BitVec.add_zero _).symm,
        rv ((r4 _ (by simp)).trans ((r13 _ (by simp)).trans ((regIs_eval hl e7).trans var_eval))), rv ((r4 _ (by simp)).trans q4), trivial⟩
      ⟨⟨rfl, by decide, Nat.zero_le _, wv w1⟩, ⟨rfl, by decide, Nat.zero_le _, wv w2⟩, ⟨rfl, by decide, Nat.zero_le _, wv w3⟩, ⟨rfl, by decide, Nat.zero_le _, wv w4⟩, ⟨rfl, by decide, Nat.zero_le _, wv w5⟩, ⟨rfl, by decide, Nat.zero_le _, wv w6⟩, ⟨rfl, by decide, Nat.zero_le _, wv w7⟩, ⟨rfl, by decide, Nat.zero_le _, wv w8⟩, ⟨rfl, by decide, Nat.zero_le _, wv hH4.ptr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (t.fw h.count (by decide) (by decide)))⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (by decide)
    refine W5.go flH_walk s4 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
    exact clone_done (q := (y, b.terms.size)) W5 hl5 hlf5 hH4 h.ok hA4 eb (t.fw h.count (by decide) (by decide)) ⟨rfl, g3', g4'⟩ ht4 var_eval rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs5 win made few

end

#guard_axioms fil_alloc
#guard_axioms fil_one
#guard_axioms clone_first

end

end ProverAsm.Bus.X64.Balance.CutState
