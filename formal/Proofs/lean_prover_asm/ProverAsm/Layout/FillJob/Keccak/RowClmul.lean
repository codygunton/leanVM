module

public import ProverAsm.Layout.FillJob.Keccak.RowLook
public import ProverAsm.Layout.FillJob.Block.ClmulLeaf
public import ProverAsm.Keccak.X64.HashMany.CallFast

/-!
# `KECCAK`'s rows: `clmul`'s call in a lookup

From both tables' loads (`Ph.T`) the walk calls `clmul` and returns to the lookup's cut `Ph.M`, the product in RAX and
RDX (ghosts 100 and 103). `cmChk` checks the walk; `clmul_step` is the step of any cut whose walk passes. The shared
call (`Block.clmul_call`) runs to the return cut without its aliases and bounds (`bare`), which read the trace: the
row's facts after the call give them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob ProverAsm.Layout.FillJob.Block
open ProverAsm.Bus.X64.LayoutTables (clmulLabel)
open ProverAsm.Keccak.X64.HashMany (callOkF callOk2_of_callOkF)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff)

@[expose] public section

/-- A cut without its aliases and bounds. -/
def bare (B : Cut2) : Cut2 := { B with aliases := [], bounds := [] }

/-- `clmul`'s results' ghosts. -/
def cmRes : List (Reg64 × Nat) := [(.rax, 100), (.rdx, 103)]

/-- The edge's ghosts. -/
def cmσ (A B : Cut2) (S : SState) : List (Nat × Sym) := mkσ edgeCap [100, 103] A B S

/-- **A walk to `clmul`'s call** passes: one leaf, the arguments the two words loaded. -/
def cmChk (A B : Cut2) (T : List (Nat × Val)) (lv : List Leaf) : Bool :=
  match lv with
  | [l] => rowCut A && rowCut B && shape.IsCut (bare B) && A.rs.drop 25 == [(28, 8), (29, 8)] &&
      Nat.ble B.rs.length 25 && l.stop == .call clmulLabel B.i && Nat.beq A.ret B.i &&
      callOkF (cmσ A B l.S) cmRes [] A (bare B) 25 l.S dirtyAll [] [] && svKeep (cmσ A B l.S) rKeep &&
      alOk [100, 103] (cmσ A B l.S) A B && bdOk [100, 103] (cmσ A B l.S) A B && shape.frameOkF true l.S &&
      writesWithin l.S [(0, 0, 3600)] && l.S.reg .rdi == some (.load 25 0 8) && l.S.reg .rsi == some (.load 26 0 8) &&
      l.S.reg .rsp == some (.ptr 0 0) && svKeep (cmσ A B l.S) (T.map (·.1)) &&
      T.all (fun p => !(List.contains [100, 103] p.1))
  | _ => false

end

public section
variable [Host] {k : Nat} {J : Job}

/-- **A cut's aliases and bounds restored.** -/
theorem at_of_bare {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k J.m0 8 J.Out H0 (bare B) P g st)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st.data) = (B.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st.data)).toNat < q.2) : At2 k J.m0 8 J.Out H0 B P g st where
  pc := h.pc
  fixed := h.fixed
  wf := h.wf
  m := { h.m with
    aliases := fun e r o hl => hal (e, r, o) (mem_of_lookup hl)
    bounds := fun e n hl => hbd (e, n) hl }
  kept := h.kept
  frame := h.frame
  outer := h.outer
  born := h.born
  p := h.p

theorem gC_cm {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {x : Nat} (h : x ∉ [100, 103]) :
    gC σ cmRes [] env d x = gOf σ env x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [cmRes, gC, gOf, Ne.symm h.1, Ne.symm h.2]

/-- **`clmul`'s call in a lookup**: from both tables' loads to the cut past it. -/
theorem clmul_step {Sc : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hJ : Start J) {A B : Cut2} {i : Nat}
    {T : List (Nat × Val)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A (LkAt J i T (fun _ _ _ => True) .T) g st) {lv : List Leaf}
    (hchk : cmChk A B T lv = true)
    (hwalk : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv → ∀ {R : MachineState → Prop},
      AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (J.tr shape) R st') lv →
      Eventually (J.tr shape) R st) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧
      At2 k J.m0 8 J.Out H0 B (LkAt J i T (fun _ _ _ => True) .M) g' st') st := by
  obtain ⟨j, hR, hT, -, a, b, hLa, hLb, hab⟩ := hA.p
  match lv, hchk with
  | [l], hchk =>
  simp only [cmChk, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcB⟩, hcb⟩, hrA⟩, hlen⟩, hstop⟩, hret⟩, hok⟩, hkp⟩, hal⟩, hbd⟩, hf⟩, hw⟩, hrdi⟩, hrsi⟩,
    hrsp⟩, hTk⟩, hTn⟩ := hchk
  have hcA : RCut A := hcA
  have hcB : RCut B := hcB
  have hr25 : ∀ r x, [(28, 8), (29, 8)][r]? = some (x, 8) → A.rs[25 + r]? = some (x, 8) := fun r x h => by
    rw [← hrA, List.getElem?_drop] at h
    exact h
  refine hwalk ⟨by show l.stop.RetOk _ k; rw [hstop, ← hret]; rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have hf' : shape.frameOk true l.S = true := Shape.frameOk_of_F hf
  have ek : ∀ d, ∀ x ∈ rKeep, gC (cmσ A B l.S) cmRes [] (A.envAt k g st.data) d x = g x := fun d x hx =>
    (gC_cm (by revert x; decide)).trans (gOf_svKeep hkp hx)
  have hdi : reg st1.data .rdi = a := (hm.regs .rdi _ hrdi).trans
    (load8_of_bytes fun u hu => by rw [base_of (hr25 0 28 rfl), Nat.zero_add]; exact hLa u hu)
  have hsi : reg st1.data .rsi = b := (hm.regs .rsi _ hrsi).trans
    (load8_of_bytes fun u hu => by rw [base_of (hr25 1 29 rfl), Nat.zero_add]; exact hLb u hu)
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (frame_region hcA.k hA st.data)]
    exact BitVec.add_zero _
  refine (clmul_call (Bc := bare B) (P' := LkAt J i T (fun _ _ _ => True) .M) hcl hSc hJ.pre hJ.s8 hcA.k hcb hA
    hR.com.com hm hpc hf' hrsp rfl (callOk2_of_callOkF hok) hlen (fun d => ek d 17 (by decide))
    (fun _ q hq => absurd hq List.not_mem_nil) (fun _ q hq => absurd hq List.not_mem_nil)
    fun st2 hq hcom2 _ _ => ?_).monoR fun st2 h2 => ?_
  · obtain ⟨-, hrax, hrdx, hso, -⟩ := hq
    have hC2 : Common J (gC (cmσ A B l.S) cmRes [] (A.envAt k g st.data) st2.data) st2.data :=
      .of hcom2 fun x hx => (ek _ x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))).trans (hR.com.2.2 x hx)
    refine ⟨j, hR.keep hC2 (ek _) fun o ho h3 => ?_, fun p hp => ?_, trivial, ?_⟩
    · exact (hso _ (frame_not_scratch hJ hSc hrsp1 ho)).trans (hi_same hJ hcA.k hA hm hw ho h3)
    · have hn := List.all_eq_true.mp hTn p hp
      simp only [Bool.not_eq_true'] at hn
      exact (gC_cm fun hm => by rw [List.contains_iff_mem.mpr hm] at hn; cases hn).trans
        ((gOf_svKeep hTk (List.mem_map_of_mem hp)).trans (hT p hp))
    · show reduceTail (reg st2.data .rax) (reg st2.data .rdx) = _
      rw [hrax, hrdx, hdi, hsi]
      exact (reduceTail_clmul a b).trans hab
  · obtain ⟨j', hR', -⟩ := h2.p
    have hab := al_bd (B := B) hJ hcA hcB hA hR'.com (ek _) (ex := [100, 103]) (fun x hx => gC_cm hx) hR.ali hal hbd
    exact ⟨_, ek _ 50 (by decide), at_of_bare h2 hab.1 hab.2⟩

end

end ProverAsm.Layout.FillJob.Keccak
