module

public import ProverAsm.Witness.X64.Linear.Steps
public import ProverAsm.Witness.X64.Tramp.Round.Chi

/-!
# `c`'s loop on the machine

`c`'s iteration `n = 64 x + z` (directive `42`, `CInv`): the walk `wC` from the template `cT`,
region 0 `a` from its position `64 x + z`, region 1 `c`'s position `n` in the frame. It writes the
position's 8 words `cw B x z w` (`cSym_eval`), and goes back to `42` with the next position (the
word loop's back edge, or the row loop's), or, after the last, on to the second zeroing loop's head
`65` (`c_spec`).
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Keccak.WitnessXor
open ProverAsm.Witness.X64.Transpose (Keeps keeps_get)
open ProverAsm.Witness.X64.Tramp.Round (WordBytes load_of_wordBytes eval_cmp_eq eval_add_lit
  eval_lit_add)
open ProverAsm.Statement.Keccak (positionsBytes linearStack)
open ProverAsm.Statement (stackOf)

@[expose] public section

section
variable [Kraken.Labels]

/-- `c`'s iteration `n`'s regions: `a` from its position `n`, `c`'s position `n`. -/
def cRegions (m0 : MachineData) (n : Nat) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi + BitVec.ofNat 64 (64 * n), 81984), (frameOf m0 + BitVec.ofNat 64 (64 * n), 64)]

/-- The ghosts: RAX, RCX, RDX, R8. -/
def cVars (d : MachineData) (j : Nat) : BitVec 64 :=
  if j = 30 then reg d .rax else if j = 31 then reg d .rcx else if j = 32 then reg d .rdx
  else reg d .r8

/-- `c`'s iteration's environment. -/
def cEnv (m0 : MachineData) (n : Nat) (d : MachineData) : Env := cT.env d (cRegions m0 n) (cVars d)

end

end

public section

/-- Two sums of an address and offsets are equal when the offsets' sums are. -/
theorem add_add_eq (x : BitVec 64) {p q r s : Nat} (h : p + q = r + s) :
    x + BitVec.ofNat 64 p + BitVec.ofNat 64 q = x + BitVec.ofNat 64 r + BitVec.ofNat 64 s := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, h]

/-- A literal plus an address and an offset. -/
theorem lit_add_ofNat (x : BitVec 64) {c p q : Nat} (h : p + c = q) :
    BitVec.ofNat 64 c + (x + BitVec.ofNat 64 p) = x + BitVec.ofNat 64 q := by
  rw [BitVec.add_comm (BitVec.ofNat 64 c), BitVec.add_assoc, ← BitVec.ofNat_add, h]

section
variable [Host] {k : Nat} {m0 : MachineData}

theorem c_wf (hpre : Pre m0) {n : Nat} (hn : n < 320) {d : MachineData} (h : CInv m0 n d) :
    (cEnv m0 n d).WFRo := by
  obtain ⟨-, -, -, ⟨hma, hna, hapS⟩, -⟩ := hpre.pre
  have hF := hpre.top
  have hS : (stackOf m0 linearStack).toNat = (frameOf m0).toNat := rfl
  unfold NoWrap Apart positionsBytes linearStack at *
  have e0 : (reg m0 .rdi + BitVec.ofNat 64 (64 * n)).toNat = (reg m0 .rdi).toNat + 64 * n :=
    toNat_off hna (by omega)
  have e1 : (frameOf m0 + BitVec.ofNat 64 (64 * n)).toNat = (frameOf m0).toNat + 64 * n :=
    toNat_off hF (by omega)
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n1 n2 hro hne hb hb' ↦ ?_)
  · simp only [cRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨fun i hi ↦ ?_,
        show (reg m0 .rdi + BitVec.ofNat 64 (64 * n)).toNat + 81984 ≤ 2 ^ 64 by omega⟩
      rw [addr_add]
      exact h.base.kept _ (hma _ (by omega))
    · refine ⟨fun i hi ↦ ?_, show (frameOf m0 + BitVec.ofNat 64 (64 * n)).toNat + 64 ≤ 2 ^ 64 by omega⟩
      rw [addr_add]
      exact h.base.kept _ (hpre.map _ (by omega))
  · have hr : r = 1 := by
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [cRegions, List.length_cons, List.length_nil] at hlt
      have : r ≠ 0 := fun h0 ↦ hro (by subst h0; decide)
      omega
    subst hr
    rcases r' with _ | _ | r'
    · simp only [cRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      omega
    · exact absurd rfl hne
    · simp [cRegions] at hb'

theorem c_match {n : Nat} {d : MachineData} (h : CInv m0 n d) : Match (cEnv m0 n d) cT.S d := by
  refine Tpl.match_of (by simp [RegionsOk, cRegions, cT]) (fun p hp ↦ ?_) (by simp [cT])
    (by simp [cT]) (fun p hp ↦ ?_) (by simp [cT]) (by simp [cT])
  · simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  · simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show reg d .rax + reg d .r8 = reg m0 .rdi + BitVec.ofNat 64 (64 * n) + BitVec.ofInt 64 81952
      rw [h.rax, h.r8, BitVec.ofInt_ofNat]
      exact add_add_eq _ (by omega)
    · show reg d .rcx + reg d .r8 = frameOf m0 + BitVec.ofNat 64 (64 * n) + BitVec.ofInt 64 32
      rw [h.rcx, h.r8, BitVec.ofInt_ofNat]
      exact add_add_eq _ (by omega)

/-- `a`'s rows from its position `n`, as the walk's loads read them. -/
theorem c_load (hpre : Pre m0) {n : Nat} (hn : n < 320) {d : MachineData} (h : CInv m0 n d)
    {y w : Nat} (hy : y < 5) (hw : w < 8) :
    (cEnv m0 n d).load 0 (20480 * y + 8 * w) 8 =
      (bOf m0 (8 * (64 * (n / 64 + 5 * y) + n % 64) + w)).toBitVec :=
  load_of_wordBytes fun t ht ↦ by
    show d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (64 * n) + BitVec.ofNat 64 _) = _
    rw [add_add_eq _ (show 64 * n + (20480 * y + 8 * w + t) =
      8 * (8 * (64 * (n / 64 + 5 * y) + n % 64) + w) + t by omega)]
    exact awords_base hpre h.base _ (by omega) t ht

/-- **`c`'s iteration `n`**: `c`'s position `n`, to the next iteration's head, or after the last
to the second zeroing loop's head. -/
theorem c_step (hp : Placed code k) (hpre : Pre m0) {n : Nat} (hn : n < 320) {d : MachineData}
    (h : CInv m0 n d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦
      (n + 1 < 320 ∧ s.pc = Host.addrOf (k + 42) ∧ CInv m0 (n + 1) s.data) ∨
      (n + 1 = 320 ∧ s.pc = Host.addrOf (k + 65) ∧ Base m0 s.data ∧
        reg s.data .rax = BitVec.ofNat 64 448 ∧ Zero0 s.data ∧ reg s.data .rdi = reg m0 .rdi ∧
        FrameW s.data.dmem (frameOf m0) 0 2560 (Cw (bOf m0))))
      ⟨d, Host.addrOf (k + 42)⟩ := by
  have hwf := c_wf hpre hn h
  have hF := hpre.top
  have h0 := wC_words
  have h1 := wC_words
  have h2 := wC_words
  obtain ⟨r0a, r0c, r0d, r08, r1a, r1c, r1d, r18, r2a, r2z⟩ := wC_regs
  -- What every leaf gives: `Base`, RDI, `c`'s words to `n + 1`.
  have leaf : ∀ S d', Match (cEnv m0 n d) S d' →
      WordsOk S 1 cSym = true ∧ Keeps S (.rsp :: .rdi :: keepRegs) = true →
      Base m0 d' ∧ reg d' .rdi = reg m0 .rdi ∧
        FrameW d'.dmem (frameOf m0) 0 (8 * (n + 1)) (Cw (bOf m0)) := by
    rintro S d' hm ⟨hwo, hk⟩
    simp only [WordsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwo
    obtain ⟨hlim, hby⟩ := hwo
    have hb : (cEnv m0 n d).regions[1]? = some (frameOf m0 + BitVec.ofNat 64 (64 * n), 64) := rfl
    have hs : SameOutside d.dmem d'.dmem (Within (frameOf m0) (64 * n) (64 * n + 64)) :=
      (hm.sameOutside_within hwf hlim).mono fun p ⟨q, hq, b, sz, hb', h1, h2⟩ ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb'
        simp only at h1 h2
        rw [toNat_off hF (by omega)] at h1 h2
        exact ⟨by omega, by omega⟩
    have hkeep : ∀ r ∈ (.rsp :: .rdi :: keepRegs : List Reg64), reg d' r = reg d r :=
      fun r hr ↦ hm.regs _ _ (keeps_get hk hr)
    refine ⟨base_of_within hpre h.base (by omega) hs (hm.kept_ro hwf) hm.df
      ((hkeep .rsp List.mem_cons_self).trans h.base.rsp)
      (fun r hr ↦ hkeep r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))),
      (hkeep .rdi (List.mem_cons_of_mem _ List.mem_cons_self)).trans h.rdi, fun k' hk' ↦ ?_⟩
    by_cases hlt : k' < 8 * n
    · exact wordBytes_keep hs (h.c k' hlt) fun t ht ↦ not_within hF (by omega) ht (.inl (by omega))
    · -- The new word `w = k' - 8 n` of `c`'s position `n`.
      have hw : k' - 8 * n < 8 := by omega
      have hwb := wordBytes_of_findWrite hm hb (o := 8 * (k' - 8 * n)) (by omega)
        (v := cSym (k' - 8 * n)) fun t ht ↦ by
          have := hby (8 * (k' - 8 * n) + t) (List.mem_range.mpr (by omega))
          rwa [show (8 * (k' - 8 * n) + t) / 8 = k' - 8 * n by omega,
            show (8 * (k' - 8 * n) + t) % 8 = t by omega] at this
      rw [cSym_eval (B := bOf m0) (x := n / 64) (z := n % 64)
        fun y hy ↦ c_load hpre hn h hy hw] at hwb
      rw [show k' = 8 * (64 * (n / 64) + n % 64) + (k' - 8 * n) by omega, Cw_eq _ (by omega) hw,
        show 0 + 8 * (8 * (64 * (n / 64) + n % 64) + (k' - 8 * n)) = 64 * n + 8 * (k' - 8 * n) by omega]
      rw [addr_add] at hwb
      exact hwb
  have hv33 : (Sym.var 33).eval (cEnv m0 n d) = BitVec.ofNat 64 (64 * (n % 64)) := h.r8
  have hv32 : (Sym.var 32).eval (cEnv m0 n d) = BitVec.ofNat 64 (n / 64 + 1) := h.rdx
  have hc33 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.var 33)) (.lit 4096)).eval
      (cEnv m0 n d) = decide (64 + 64 * (n % 64) = 4096) :=
    eval_cmp_eq (eval_lit_add hv33 64) (by omega) (by decide)
  have hc32 : (SBool.cmp .eq .W64 (.var 32) (.lit 5)).eval (cEnv m0 n d) = decide (n / 64 + 1 = 5) :=
    eval_cmp_eq hv32 (by omega) (by decide)
  refine ProverAsm.Runtime.walk_thenIn hp wC hwf (.of ⟨ProverAsm.Runtime.roIn (show 0 ∈ [0] by decide) (a_in
      (by omega)),
    ProverAsm.Runtime.rwIn (stack_in (by omega)), trivial⟩) ⟨trivial, trivial, trivial, trivial⟩ rfl (c_match h)
    ⟨fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_,
      fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · -- The word loop's back edge.
    have hz : ¬ 64 + 64 * (n % 64) = 4096 := by
      have hce : (!decide (64 + 64 * (n % 64) = 4096)) = true := by rw [← hc33]; exact hcs.1
      simpa using hce
    obtain ⟨hB', hrdi, hc⟩ := leaf _ _ hm (h0 _ List.mem_cons_self)
    refine .inl ⟨by omega, hpc, ⟨hB', hrdi, ?_, ?_, ?_, ?_, hc⟩⟩
    · rw [reg_of hm r0a, show (n + 1) / 64 = n / 64 by omega]
      exact h.rax
    · rw [reg_of hm r0c, show (n + 1) / 64 = n / 64 by omega]
      exact h.rcx
    · rw [reg_of hm r0d, show (n + 1) / 64 = n / 64 by omega]
      exact h.rdx
    · rw [reg_of hm r08, eval_lit_add hv33 64]
      congr 1
      omega
  · -- The row loop's back edge.
    have hz : 64 + 64 * (n % 64) = 4096 := by
      have hce : (!decide (64 + 64 * (n % 64) = 4096)) = false := by rw [← hc33]; exact hcs.2.1
      simpa using hce
    have hx : ¬ n / 64 + 1 = 5 := by
      have hce : (!decide (n / 64 + 1 = 5)) = true := by rw [← hc32]; exact hcs.1
      simpa using hce
    obtain ⟨hB', hrdi, hc⟩ := leaf _ _ hm (h1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hq : (n + 1) / 64 = n / 64 + 1 := by omega
    refine .inl ⟨by omega, hpc, ⟨hB', hrdi, ?_, ?_, ?_, ?_, hc⟩⟩
    · rw [reg_of hm r1a]
      show BitVec.ofNat 64 4096 + reg d .rax = _
      rw [h.rax, hq]
      exact lit_add_ofNat _ (by omega)
    · rw [reg_of hm r1c]
      show BitVec.ofNat 64 4096 + reg d .rcx = _
      rw [h.rcx, hq]
      exact lit_add_ofNat _ (by omega)
    · rw [reg_of hm r1d, eval_add_lit hv32 1, hq]
    · rw [reg_of hm r18, show (n + 1) % 64 = 0 by omega]
      rfl
  · -- After the last position.
    have hz : 64 + 64 * (n % 64) = 4096 := by
      have hce : (!decide (64 + 64 * (n % 64) = 4096)) = false := by rw [← hc33]; exact hcs.2.1
      simpa using hce
    have hx : n / 64 + 1 = 5 := by
      have hce : (!decide (n / 64 + 1 = 5)) = false := by rw [← hc32]; exact hcs.1
      simpa using hce
    obtain ⟨hB', hrdi, hc⟩ := leaf _ _ hm
      (h2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hn' : n + 1 = 320 := by omega
    refine .inr ⟨hn', hpc, hB', reg_of hm r2a, zero0_of hm r2z, hrdi, ?_⟩
    rw [hn'] at hc
    exact hc

/-- **`c`'s loop** (`42 → 65`): `c`'s 2560 words, to the second zeroing loop's head. -/
theorem c_spec (hp : Placed code k) (hpre : Pre m0) {d : MachineData} (h : CInv m0 0 d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 65) ∧ Base m0 s.data ∧
      reg s.data .rax = BitVec.ofNat 64 448 ∧ Zero0 s.data ∧ reg s.data .rdi = reg m0 .rdi ∧
      FrameW s.data.dmem (frameOf m0) 0 2560 (Cw (bOf m0))) ⟨d, Host.addrOf (k + 42)⟩ :=
  count_loop (N := 320) (P := fun n st ↦ st.pc = Host.addrOf (k + 42) ∧ CInv m0 n st.data)
    (fun n st hn ⟨hpc, h⟩ ↦ by
      obtain ⟨d, pc⟩ := st
      simp only at hpc
      subst hpc
      exact (c_step hp hpre hn h).monoR fun s hs ↦ hs.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩)
        fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩) 319 0 _ rfl ⟨rfl, h⟩

end

end

end ProverAsm.Witness.X64.Linear
