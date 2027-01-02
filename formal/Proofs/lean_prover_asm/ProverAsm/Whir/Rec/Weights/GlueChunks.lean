module

public import ProverAsm.Whir.Rec.Weights.GlueOpen
public import ProverX64V3Clmul.Whir.FnDisp.Chunk
public import Elf.X64.Sym.Div
import all ProverAsm.Whir.Rec.Weights.GlueWalks
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The glue: the width of a chunk and the number of the chunks (x86-64)

- `div_rest`, `div_go`: a division of the recursive prover's code, as a step that keeps the memory; with its rest, and without.
- `share`: from a 32nd part of a thread's share (directives 6336 and 6341) to the number of the chunks (6380), by either division.
- `glue_chunks`: from the return of `powers` (6296) to there: the two tests of the tables' lengths do not fail.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 6296 to 6380. -/
def wroteC : List (Nat × Nat) := [(288, 312), (376, 392), (640, 648), (744, 752), (960, 984)]

/-- **The chain of pointers of the job** but for its two last links: the closure's words, the view of the weight's buffer `b`. -/
structure GlueReady [Kraken.Labels] (m0 : MachineData) (b pw : BitVec 64) (w n : Nat) (m : MachineData) : Prop where
  r14 : reg m .r14 = BitVec.ofNat 64 ((n + w - 1) / w)
  w744 : FrWord m0 744 w m
  w288 : FrWord m0 288 (fr m0 744).toNat m
  w296 : FrWord m0 296 (fr m0 3136).toNat m
  w304 : FrWord m0 304 (fr m0 376).toNat m
  w640 : FrWord m0 640 (fr m0 288).toNat m
  w960 : FrWord m0 960 b.toNat m
  w968 : FrWord m0 968 w m
  w976 : FrWord m0 976 n m
  w376 : FrWord m0 376 (off pw 24).toNat m
  w384 : FrWord m0 384 2 m

/-- The number of the scalars, `1` at the least. -/
def nE : Sym := .bin .add .W64 (.var 19) (.ite (.cmp .ult .W64 (.var 19) (.lit 1)) (.lit 1) (.lit 0))
/-- The share, rounded up. -/
def qE : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 20) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 21) (.lit 1)) (.lit 1) (.lit 0))
/-- The share, `64` at the least. -/
def mE : Sym := .ite (.cmp .ult .W64 qE (.lit 65)) (.lit 64) qE
/-- The width of a chunk. -/
def cE : Sym := .ite (.not (.cmp .ult .W64 nE mE)) mE nE
/-- One less than the scalars and the width together. -/
def numE : Sym := .bin .sub .W64 (.bin .add .W64 (.var 19) cE) (.lit 1)

def limU : List (Nat × Nat × Nat) := [(0, 296, 320), (0, 648, 656), (0, 752, 760), (0, 968, 992)]

/-- What a leaf of the walks from 6336 and 6341 is. -/
def uLeaf (i : Nat) (S : SState) : Bool :=
  writesWithin S limU && S.reg .rsp == some (.ptr 0 (8 : Nat)) && S.reg .rax == some numE && S.reg .rcx == some cE && S.reg .rdx == some (.lit 0) && hasWord (atU i) S 0 752 cE && hasWord (atU i) S 0 296 (.ptr 0 752) &&
    hasWord (atU i) S 0 304 (.ptr 0 3144) && hasWord (atU i) S 0 312 (.ptr 0 384) && hasWord (atU i) S 0 648 (.ptr 0 296) && hasWord (atU i) S 0 968 (.var 22) && hasWord (atU i) S 0 976 cE && hasWord (atU i) S 0 984 (.var 19)

def uOk (i : Nat) : Bool := match run recCode jtU cutsU (atU i).i (atU i).S with
  | some [⟨_, S0, t0⟩, ⟨_, S1, t1⟩] => decide (t0 = .at 6378 ∧ t1 = .at 6373) && (uLeaf i S0 && uLeaf i S1)
  | _ => false

end

public section

theorem u_ok : uOk 6336 = true ∧ uOk 6341 = true := by decide +kernel

theorem u_run {i : Nat} (hi : i = 6336 ∨ i = 6341) : ∃ c0 c1 S0 S1, run recCode jtU cutsU (atU i).i (atU i).S = some [⟨c0, S0, .at 6378⟩, ⟨c1, S1, .at 6373⟩] ∧ uLeaf i S0 = true ∧ uLeaf i S1 = true := by
  have h : uOk i = true := by rcases hi with rfl | rfl; exacts [u_ok.1, u_ok.2]
  unfold uOk at h
  split at h
  · rename_i c0 S0 t0 c1 S1 t1 he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
    exact ⟨c0, c1, S0, S1, he, h1, h2⟩
  · cases h

/-- **The width of a chunk** is between `1` and the number of the scalars. -/
theorem width_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.vars 19 = BitVec.ofNat 64 n) (hn : 0 < n) (hn64 : n < 2 ^ 64) : ∃ w, 0 < w ∧ w ≤ n ∧ cE.eval env = BitVec.ofNat 64 w := by
  have e1 : nE.eval env = BitVec.ofNat 64 n := by
    show BinOp.apply .add .W64 (env.vars 19) (if CmpOp.apply .ult .W64 (env.vars 19) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [h, ult_nat hn64 (by decide), ite_eq_right (by rw [decide_eq_true_iff]; omega), add_nat]
    rfl
  have sf : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e2 : 0 < (mE.eval env).toNat := by
    show 0 < (if CmpOp.apply .ult .W64 (qE.eval env) (BitVec.ofNat 64 65) = true then BitVec.ofNat 64 64 else qE.eval env).toNat
    by_cases hc : CmpOp.apply .ult .W64 (qE.eval env) (BitVec.ofNat 64 65) = true
    · rw [ite_eq_left hc]; decide
    · rw [ite_eq_right hc]
      rw [sf (qE.eval env), ult_nat (qE.eval env).isLt (by decide), decide_eq_true_iff] at hc
      omega
  show ∃ w, _ ∧ _ ∧ (if (!CmpOp.apply .ult .W64 (nE.eval env) (mE.eval env)) = true then mE.eval env else nE.eval env) = _
  rw [e1]
  by_cases hc : (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (mE.eval env)) = true
  · rw [ite_eq_left hc]
    rw [sf (mE.eval env), ult_nat hn64 (mE.eval env).isLt, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨_, e2, by omega, sf _⟩
  · rw [ite_eq_right hc]
    exact ⟨n, hn, Nat.le_refl _, rfl⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k n i : Nat} {b : BitVec 64} {L : List (Nat × Nat)} {st s0 : MachineState} {R : MachineState → Prop}

/-- **A division** of the recursive prover's code at directive `i`, with its rest. -/
theorem div_rest (hp : Placed recCode k) {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} (hi : recCode[i]? = some (divDir w r)) (hpc : st.pc = Host.addrOf (k + i)) (hdx : reg st.data .rdx = 0)
    (hne : low w (reg st.data r) ≠ 0) (hr : Reaches s0 st) (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      rspOf st'.data = rspOf st.data → reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) → reg st'.data .rdx = umodW w (reg st.data .rax) (reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  let qr : Nat → BitVec 64 := fun j ↦ if j = 0 then udivW w (reg m .rax) (reg m r) else umodW w (reg m .rax) (reg m r)
  have hm : Match (Env.ofMachine m [] qr 0) (init []) m := match_ofMachine trivial trivial trivial trivial trivial
  have h := step_div hw (i := 0) (j := 1) (placed_infix hp hi) hm (by rw [show m.regs.get64 .rdx = 0 from hdx]; rcases hw with rfl | rfl <;> rfl) hne rfl rfl
  refine (eventually_reaches h).bind fun s ⟨⟨h1, h2⟩, hr'⟩ ↦ ?_
  have hk : ∀ r, calleeSaved r = true → (afterDiv 0 1 (init [])).reg r = some (.reg r) := by intro r; cases r <;> decide
  exact cont s h1 (h2.dmem_eq (Env.wf_nil _ _ _) rfl) h2.df (fun r hr ↦ h2.regs r _ (hk r hr)) (h2.regs .rsp (.reg .rsp) rfl) (h2.regs .rax (.var 0) rfl) (h2.regs .rdx (.var 1) rfl) (hr.trans hr')

/-- **A division** of the recursive prover's code at directive `i`. -/
theorem div_go (hp : Placed recCode k) {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} (hi : recCode[i]? = some (divDir w r)) (hpc : st.pc = Host.addrOf (k + i)) (hdx : reg st.data .rdx = 0)
    (hne : low w (reg st.data r) ≠ 0) (hr : Reaches s0 st) (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      rspOf st'.data = rspOf st.data → reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  div_rest hp hw hi hpc hdx hne hr fun st' h1 h2 h3 h4 h5 h6 _ h8 ↦ cont st' h1 h2 h3 h4 h5 h6 h8

/-- **A step that keeps the memory and the stack.** -/
theorem _root_.ProverAsm.Whir.Rec.Commit.Mid.still (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : 48 ≤ S) (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own L st.data) {m' : MachineData}
    (h1 : m'.dmem = st.data.dmem) (h2 : m'.df = st.data.df) (h3 : rspOf m' = rspOf st.data) : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own L m' := by
  refine ⟨⟨h.kept.walk H hS (h3.trans h.kept.rsp) h2 (fun q hq ↦ by rw [h1]; exact hq) (W := fun _ ↦ False) (fun q _ ↦ by rw [h1]) fun _ h ↦ h.elim, by rw [h1]; exact h.frame, by rw [h1]; exact h.same, h.sub⟩, fun q hq ↦ by rw [h1]; exact h.state q hq⟩

/-- **From the share to the number of the chunks.** -/
theorem share (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hi : i = 6336 ∨ i = 6341)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own L st.data) (w88 : FrWord m0 88 n st.data) (w464 : FrWord m0 464 b.toNat st.data) (hn : 0 < n) (hn31 : n < 2 ^ 31) (pw : BitVec 64)
    (w376 : FrWord m0 376 (off pw 24).toNat st.data) (w384 : FrWord m0 384 2 st.data)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ st' w, 0 < w → w ≤ n → Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own (L ++ frOf limU) st'.data → GlueReady m0 b pw w n st'.data → st'.pc = Host.addrOf (k + 6380) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨c0, c1, S0, S1, hw, a0, a1⟩ := u_run hi
  have hE0 : ∀ m : MachineData, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 n, reg st.data .rax, reg st.data .rdx, b]
  have hA : WideAt m0 recFrame [] (atU i) g := rfl
  obtain ⟨w, hw0, hwn, hcw⟩ := width_eval (env := (atU i).envAt k g st.data) (n := n) rfl hn (by omega)
  have hnum : numE.eval ((atU i).envAt k g st.data) = BitVec.ofNat 64 (n + w - 1) := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n) (cE.eval _)) (BitVec.ofNat 64 1) = _
    rw [hcw, add_nat, sub_nat (by omega) (by omega)]
  -- A leaf, its division and the move of the quotient.
  have key : ∀ {c : List (SBool × Bool)} {SS : SState} {j : Nat} {wd : Width} (hwd : wd = .W32 ∨ wd = .W64), uLeaf i SS = true → (j = 6378 ∧ wd = .W32 ∨ j = 6373 ∧ wd = .W64) → recCode[j]? = some (divDir wd .rcx) →
      ∀ st1, (⟨c, SS, .at j⟩ : Leaf).Holds ((atU i).envAt k g st.data) k st1 → Reaches s0 st1 → Eventually (step1 Host.exe) R st1 := by
    intro c SS j wd hwd hl hj hd st1 hh hr1
    simp only [uLeaf, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, v1⟩, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, v7⟩, v8⟩ := hl
    obtain ⟨hM1, fw, rg, -⟩ := seg_leaf H hAr hS hM.kept hA (hE0 _) hM.sub hh (f' := recFrame) (o := 8) l2 (by omega) l1 fun p hp ↦ by
      simp only [limU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
    have ptr : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval ((atU i).envAt k g st.data) = fr m0 o := fun o ↦ wide_ptr hA o
    have hcx : reg st1.data .rcx = BitVec.ofNat 64 w := (rg .rcx l4).trans hcw
    have hax : reg st1.data .rax = BitVec.ofNat 64 (n + w - 1) := (rg .rax l3).trans hnum
    have lo : ∀ x, x < 2 ^ 32 → (low wd (BitVec.ofNat 64 x)).toNat = x := fun x hx ↦ by
      rcases hwd with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] <;> omega
    have hdiv : udivW wd (reg st1.data .rax) (reg st1.data .rcx) = BitVec.ofNat 64 ((n + w - 1) / w) := by
      rw [hax, hcx]
      unfold udivW
      rw [lo _ (by omega), lo _ (by omega)]
    refine div_go hp hwd hd hh.2.2 (rg .rdx l5) (fun h0 ↦ ?_) hr1 fun st2 p2 e1 e2 e3 e4 e5 hr2 ↦ ?_
    · rw [hcx] at h0
      have := congrArg BitVec.toNat h0
      rw [lo _ (by omega)] at this
      have h00 : (0 : BitVec wd.bits).toNat = 0 := by rcases hwd with rfl | rfl <;> rfl
      omega
    have hM2 := (hM.trans_keep hM1).still H (by omega) e1 e2 e4
    have f2 : ∀ {o v}, FrWord m0 o v st1.data → FrWord m0 o v st2.data := fun h ↦ by unfold FrWord; rw [e1]; exact h
    have hq : (n + w - 1) / w < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    let g2 := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, 0, BitVec.ofNat 64 ((n + w - 1) / w)]
    -- The quotient goes to R14.
    have fin : ∀ {st3 : MachineState} {SQ : SState} {cc : List (SBool × Bool)} {A : Cut2}, WideAt m0 recFrame [] A g2 → (⟨cc, SQ, .at 6380⟩ : Leaf).Holds (A.envAt k g2 st2.data) k st3 → SQ.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin SQ [] = true →
        reg st3.data .r14 = BitVec.ofNat 64 ((n + w - 1) / w) → Reaches s0 st3 → Eventually (step1 Host.exe) R st3 := by
      intro st3 SQ cc A hA3 hh3 q1 q2 q3 hr3
      obtain ⟨hM3, -, -, -⟩ := seg_leaf H hAr hS hM2.kept hA3 (hE0 _) hM2.sub hh3 (f' := recFrame) (o := 8) q1 (by omega) q2 fun p hp ↦ absurd hp List.not_mem_nil
      have hM4 := hM2.trans_keep hM3
      rw [show frOf [] = [] from rfl, List.append_nil] at hM4
      have f3 : ∀ {o v}, o + 8 ≤ frN → FrWord m0 o v st1.data → FrWord m0 o v st3.data := fun ho h ↦ hM3.word (f2 h) rfl ho
      have cw : (cE.eval ((atU i).envAt k g st.data)).toNat = w := by rw [hcw, nat64 (by omega)]
      have f0 : ∀ {o v}, clear (frOf limU) o = true → o + 8 ≤ frN → FrWord m0 o v st.data → FrWord m0 o v st3.data := fun hc ho h ↦ f3 ho (hM1.word h hc ho)
      refine cont st3 w hw0 hwn hM4 ⟨q3, f3 (by decide) (cw ▸ fw (o := 744) v1), f3 (by decide) (ptr 744 ▸ fw (o := 288) v2), f3 (by decide) (ptr 3136 ▸ fw (o := 296) v3), f3 (by decide) (ptr 376 ▸ fw (o := 304) v4), f3 (by decide) (ptr 288 ▸ fw (o := 640) v5),
        f3 (by decide) (fw (o := 960) v6), f3 (by decide) (cw ▸ fw (o := 968) v7), f3 (by decide) ?_, f0 (by decide) (by decide) w376, f0 (by decide) (by decide) w384⟩ hh3.2.2 hr3
      have := fw (o := 976) v8
      rwa [show (Sym.eval ((atU i).envAt k g st.data) (.var 19)).toNat = n from nat64 (by omega)] at this
    have rax : reg st2.data .rax = BitVec.ofNat 64 ((n + w - 1) / w) := e5.trans hdiv
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine seg_walk H hS hp hM2.kept wQ2 (A := atQ 6379) (g := g2) rfl (hE0 _) p2 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
        (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun st3 hh3 hr3 ↦ fin (A := atQ 6379) rfl hh3 rfl (by decide +kernel) ?_ hr3, trivial⟩
      · simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr rax)
      · refine (hh3.1.regs .r14 _ rfl).trans ?_
        show UnOp.apply .trunc .W32 (BitVec.ofNat 64 ((n + w - 1) / w)) = _
        generalize (n + w - 1) / w = x at hq ⊢
        apply BitVec.eq_of_toNat_eq
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
    · refine seg_walk H hS hp hM2.kept wQ1 (A := atQ 6374) (g := g2) rfl (hE0 _) p2 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
        (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr2 ⟨fun st3 hh3 hr3 ↦ fin (A := atQ 6374) rfl hh3 rfl (by decide +kernel) (hh3.1.regs .r14 _ rfl) hr3, trivial⟩
      simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rax)
  refine seg_walk H hS hp hM.kept hw hA (hE0 _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr
    ⟨key (.inl rfl) a0 (.inl ⟨rfl, rfl⟩) (by decide +kernel), key (.inr rfl) a1 (.inr ⟨rfl, rfl⟩) (by decide +kernel), trivial⟩
  · simp only [atU, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
  · simp only [atU, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w88⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w464⟩⟩

/-- **From the return of `powers` to the number of the chunks.** -/
theorem glue_chunks {e0 e1 pw : BitVec 64} {c0' : Nat} {lam : E} (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hT : T < 2 ^ 56)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own L st.data) (G : GlueLay m0 e0 e1 pw c0' n lam st.data) (w88 : FrWord m0 88 n st.data) (w464 : FrWord m0 464 b.toNat st.data)
    (hn : 0 < n) (hn31 : n < 2 ^ 31) (hpc : st.pc = Host.addrOf (k + 6296)) (hr : Reaches s0 st)
    (cont : ∀ st' w, 0 < w → w ≤ n → Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own (L ++ wroteC) st'.data → FrSame m0 recFrame frN wroteC st.data.dmem st'.data.dmem → GlueReady m0 b pw w n st'.data →
      st'.pc = Host.addrOf (k + 6380) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hE0 : ∀ m : MachineData, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [pw, BitVec.ofNat 64 n]
  have hA : WideAt m0 recFrame [] atW g := rfl
  have hnn : ∀ v : BitVec 64, CmpOp.apply .eq .W64 v v = true := fun v ↦ by simp [CmpOp.apply]
  refine seg_walk H hS hp hM.kept wW hA (hE0 _) hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hh _ ↦ ?_, fun s1 hh _ ↦ ?_, fun s1 hh hr1 ↦ ?_, trivial⟩
  · simp only [atW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, G.w144⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, G.w152⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w88⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat G.w3152⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat G.w3200⟩⟩
  · have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) = true := hh.2.1.1
    rw [hnn] at h
    cases h
  · have h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) = true := hh.2.1.1
    rw [hnn] at h
    cases h
  obtain ⟨hM1, fw, -, -⟩ := seg_leaf H hAr hS hM.kept hA (hE0 _) hM.sub hh (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 296, 304), (0, 384, 400), (0, 968, 976)]) (by decide +kernel) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM2 := hM.trans_keep hM1
  have x376 : FrWord m0 376 (off pw 24).toNat s1.data := by
    have := fw (o := 376) (v := .bin .add .W64 (.lit 24) (.var 18)) (by decide +kernel)
    rwa [show Sym.eval (atW.envAt k g st.data) (.bin .add .W64 (.lit 24) (.var 18)) = off pw 24 from by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) pw = pw + BitVec.ofNat 64 24
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _] at this
  have x384 : FrWord m0 384 2 s1.data := fw (o := 384) (v := .lit 2) (by decide +kernel)
  have x88 : FrWord m0 88 n s1.data := hM1.word w88 (by decide) (by decide)
  have x464 : FrWord m0 464 b.toNat s1.data := hM1.word w464 (by decide) (by decide)
  -- The number of the threads.
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hM2.kept
  let g1 : Nat → BitVec 64 := fun j ↦ match j with | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8) | 19 => BitVec.ofNat 64 n | 23 => BitVec.ofNat 64 perf | 24 => BitVec.ofNat 64 eff | 30 => addrOf topologyLabel | _ => 0
  have hA1 : Reads atN0 recFrame 8 S m0 s1.data.dmem g1 [(addrOf topologyLabel, 20)] := ⟨rfl, fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hro1, List.pairwise_singleton _ _, by decide⟩
  have hsh : BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (T * 32) := by rw [add_nat, shl_nat _ (by decide)]; congr 1; omega
  refine ro_walk H hAr hA1 hM2.kept hS hp wN0 hh.2.2 (fun q hq ↦ ?_) (fun w hw hw0 ↦ ?_) (fun w hw hw0 ↦ ?_) (fun q hq ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) rfl rfl ⟨trivial, trivial, trivial, trivial⟩ hr1
    ⟨fun s2 hl _ ↦ ?_, fun s2 hl hr2 ↦ ?_, fun s2 hl hr2 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hq
    rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA1.eval_ptr (k := k) 0]
    exact hM2.kept.rsp.trans (by unfold slot; simp)
  · simp only [atN0, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨rfl, by decide, word_nat x88⟩
    all_goals exact absurd hw0 (by decide)
  · simp only [atN0, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · intro i hi
      have := known_word (d := s1.data) (word_nat t1) hi
      show s1.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := s1.data) (word_nat t2) hi
      show s1.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      show s1.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · simp only [atN0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    rfl
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 5)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [hsh, eq_nat (by omega) (by decide), decide_eq_true_iff] at h
    omega
  all_goals
    have hM3 := hM2.leaf H hAr hS hA1 hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) rfl
    have fz := (Mid.start hM2.kept).leaf H hAr hS hA1 hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) rfl
    rw [show frOf [] = [] from rfl, List.append_nil] at hM3
    have hax : reg s2.data .rax = BitVec.ofNat 64 n := hl.1.regs .rax _ rfl
    have hcx : reg s2.data .rcx = BitVec.ofNat 64 (T * 32) := (hl.1.regs .rcx _ rfl).trans hsh
    have hdx : reg s2.data .rdx = 0 := hl.1.regs .rdx _ rfl
    have y88 : FrWord m0 88 n s2.data := fz.word x88 (by decide) (by decide)
    have y464 : FrWord m0 464 b.toNat s2.data := fz.word x464 (by decide) (by decide)
    have y376 : FrWord m0 376 (off pw 24).toNat s2.data := fz.word x376 (by decide) (by decide)
    have y384 : FrWord m0 384 2 s2.data := fz.word x384 (by decide) (by decide)
    have hT0 : 0 < T * 32 := by omega
    -- From the division's end on.
    have go : ∀ {i : Nat}, i = 6336 ∨ i = 6341 → ∀ s3 : MachineState, s3.pc = Host.addrOf (k + i) → s3.data.dmem = s2.data.dmem → s3.data.df = s2.data.df → rspOf s3.data = rspOf s2.data → Reaches s0 s3 → Eventually (step1 Host.exe) R s3 := by
      intro i hi s3 p3 e1 e2 e4 hr3
      have f3 : ∀ {o v}, FrWord m0 o v s2.data → FrWord m0 o v s3.data := fun h ↦ by unfold FrWord; rw [e1]; exact h
      have hM4 := hM3.still H (by omega) e1 e2 e4
      refine share hp H hAr hS hi ((Mid.start hM4.kept).less hM4.sub) (f3 y88) (f3 y464) hn hn31 pw (f3 y376) (f3 y384) p3 hr3 fun st' w h0 h1 h2 h3 h4 h5 ↦ ?_
      have h6 := (hM4.trans_keep h2).norm (L' := L ++ wroteC) ?_
      · refine cont st' w h0 h1 h6 ?_ h3 h4 h5
        have h7 := hM1.frame.trans ((fz.still H (by omega) e1 e2 e4).frame.trans h2.frame)
        exact h7.mono (by decide)
      · simp only [List.all_append, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Nat.ble_eq, List.mem_append]
        refine ⟨⟨fun r hr ↦ .inr ⟨r, .inl hr, Nat.le_refl _, Nat.le_refl _⟩, fun r hr ↦ .inr ?_⟩, fun r hr ↦ absurd hr List.not_mem_nil, fun r hr ↦ .inr ?_⟩
        · obtain ⟨r', h1, h2⟩ := (show ∀ r ∈ frOf [(0, 296, 304), (0, 384, 400), (0, 968, 976)], ∃ r' ∈ wroteC, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 by decide) r hr
          exact ⟨r', .inr h1, h2⟩
        · obtain ⟨r', h1, h2⟩ := (show ∀ r ∈ frOf limU, ∃ r' ∈ wroteC, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 by decide) r hr
          exact ⟨r', .inr h1, h2⟩
  · have h32 : T * 32 < 2 ^ 32 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hl.2.1.1
      rw [hsh] at h
      have h7 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, h7, beq_iff_eq] at h
      have h : ((BitVec.ofNat 64 n ||| BitVec.ofNat 64 (T * 32)) >>> 32).toNat = 0 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, nat64 (by omega), nat64 (show T * 32 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow] at h
      have h8 : T * 32 ≤ n ||| T * 32 := Nat.right_le_or
      have h9 : (n ||| T * 32) / 2 ^ 32 = 0 := h
      omega
    refine div_go hp (.inl rfl) (r := .rcx) (by decide +kernel) hl.2.2 hdx (fun h0 ↦ ?_) hr2 fun s3 p3 e1 e2 _ e4 _ hr3 ↦ go (.inr rfl) s3 p3 e1 e2 e4 hr3
    rw [hcx] at h0
    have h0 : (low .W32 (BitVec.ofNat 64 (T * 32))).toNat = 0 := congrArg BitVec.toNat h0
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at h0
    omega
  · refine div_go hp (.inr rfl) (r := .rcx) (by decide +kernel) hl.2.2 hdx (fun h0 ↦ ?_) hr2 fun s3 p3 e1 e2 _ e4 _ hr3 ↦ go (.inl rfl) s3 p3 e1 e2 e4 hr3
    rw [hcx] at h0
    have h0 : (low .W64 (BitVec.ofNat 64 (T * 32))).toNat = 0 := congrArg BitVec.toNat h0
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at h0
    omega

end

#guard_axioms share
#guard_axioms glue_chunks

end

end ProverAsm.Whir.Rec.Weights
