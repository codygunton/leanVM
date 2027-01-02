module

public import ProverAsm.Bus.X64.Table.Prove.Form.UsedCols
public import ProverAsm.Contract.Sort.Pcs
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The list of the columns, as the sort has it

- `Lst`: the machine at a directive, the `Vec` `u` with the numbers `M`. `lst_walk`: a walk that reads windows of the list and writes at most one number.
- `sort_step`: the call of `ipnsort<usize>` (`UsizeSorts`).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Statement.RawVec (coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false


@[expose] public section

/-- **`ipnsort<usize>` returns with its slice sorted**, and leaves the hole alone. -/
def UsizeSorts [Host] (rt : Runtime) (S : Nat) : Prop := ∀ σ xs, Spec (Kraken.label! ProverAsm.Contract.Sort.ipnsortUsizeLabel) (ProverAsm.Contract.Sort.SortPre rt S σ UsizeAt 8 21 xs) fun m m' ↦
  ProverAsm.Contract.Sort.SortPost rt S σ UsizeAt 8 (List.Pairwise (· ≤ ·)) xs m m' ∧ HoleKept m m'

/-- **The `Vec` `u` has the numbers `M`**, the machine at directive `j`, with `E` of the other registers. R14 has the transcript's address, R15 the tables'. -/
structure Lst [Host] (X : Ctx) (j : Nat) (E : MachineData → Prop) (u : VecHdr) (M : List Nat) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + j)
  parts : Parts X (u.block 8) σ' v e gv rv gs st
  hdr : HdrAt X st.data 704 u
  buf : Buf st.data.dmem u 1 oneR M
  len : FW X.c st.data 720 M.length
  r14 : reg st.data .r14 = reg X.c.m0 .r8
  r15 : reg st.data .r15 = X.P.tables
  ext : E st.data

/-- Place `i` of the list. -/
abbrev at8 (u : VecHdr) (i : Nat) : BitVec 64 := off u.ptr (8 * i)

/-- Is the leaf at a cut, with the registers that the loops keep? -/
def keepAt (S : SState) : Bool := regsAt S [(.r14, .var 30), (.r15, .var 31)]

end

public section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {M : List Nat} {j : Nat} {E : MachineData → Prop} {A : Cut2} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)}

/-- The list's bounds. -/
theorem Lst.sizes (C : Lst X j E u M σ' v e gv rv gs st) : M.length ≤ u.cap.toNat ∧ u.cap.toNat < 2 ^ 60 := ⟨C.buf.le, by have := C.buf.size; omega⟩

theorem getD_word {d : DataMem} {i : Nat} (h : Buf d u 1 oneR M) (hi : i < M.length) : ProverAsm.Runtime.WordAt d (at8 u i) 8 (BitVec.ofNat 64 (M.getD i 0)).toNat := by
  have := h.ws.get hi (show 0 < 1 by decide)
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact this

/-- A number of the list, from a window's start. -/
theorem Lst.word (C : Lst X j E u M σ' v e gv rv gs st) {a b o : Nat} (hb : a + b < M.length) (ho : o = 8 * b) : ByteWord st.data.dmem (at8 u a + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 (M.getD (a + b) 0)) := by
  subst ho
  rw [off_add, ← Nat.mul_add]
  exact .of (getD_word C.buf hb) rfl

theorem Lst.held (C : Lst X j E u M σ' v e gv rv gs st) (h0 : 0 < M.length) : (u.ptr, 8 * u.cap.toNat) ∈ u.block 8 ∧ (u.ptr, 8 * u.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := by
  have := C.sizes
  have um : (u.ptr, 8 * u.cap.toNat) ∈ u.block 8 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  exact ⟨um, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ um))⟩

/-- **A walk of the sort or of the removal of repeats.** Its regions are windows of the list. Each leaf writes nothing, or one number in a window, or is a call that the caller follows. -/
theorem lst_walk {R : MachineState → Prop} (G : Good X) (C : Lst X j E u M σ' v e gv rv gs st) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh X.c vs) = frameReg X.c.m0 :: rs)
    (hr : AllOf (fun r ↦ ∃ a k, r = (at8 u a, 8 * k) ∧ 0 < k ∧ a + k ≤ M.length) rs) (hp : SepRo A.ro 1 rs) (hi : A.i = j) {rg : List (Reg64 × Sym)} (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: (.r14, .var 30) :: (.r15, .var 31) :: rg)
    (h30 : gh X.c vs 30 = reg X.c.m0 .r8) (h31 : gh X.c vs 31 = X.P.tables)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt X.k (gh X.c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt X.k (gh X.c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt X.k (gh X.c vs) st.data))) A.words)
    (hlb : A.labels = []) (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt X.k (gh X.c vs) st.data) = (A.envAt X.k (gh X.c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases) (hvr : A.vregs = []) (hbd : A.bounds = [])
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt X.k (gh X.c vs) st.data) X.k) lv)
    (cont : AllOf (fun lf ↦ ((QuietAt lf.S 8 [] && keepAt lf.S) = true ∧
        ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → (∀ {j' E'}, st1.pc = Host.addrOf (X.k + j') → E' st1.data → Lst X j' E' u M σ' v e gv rv gs st1) → Eventually (step1 Host.exe) R st1) ∨
      (∃ a k b x y, (A.regions (gh X.c vs))[1]? = some (at8 u a, 8 * k) ∧ a + k ≤ M.length ∧ b < k ∧ (WinAt lf.S 8 [] (1, 8 * b, 8 * b + 8) && keepAt lf.S && wordsAt A lf.S 1 [(8 * b, y)]) = true ∧ y.eval (A.envAt X.k (gh X.c vs) st.data) = BitVec.ofNat 64 x ∧
        ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → (∀ {j' E'}, st1.pc = Host.addrOf (X.k + j') → E' st1.data → Lst X j' E' u (M.set (a + b) x) σ' v e gv rv gs st1) → Eventually (step1 Host.exe) R st1) ∨
      ∃ o f', o + f' = depth X.c.m0 + 8 ∧ QuietAt lf.S o [] = true ∧ ∀ st1, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 → KeptC X.c f' σ' X.lines (X.own (u.block 8 ++ grpBlocks v e gv rv)) st1.data →
        Stay X.c [] (X.own (u.block 8 ++ grpBlocks v e gv rv)) st.data st1.data → Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  have hk := C.parts.bld.kept G
  have hsz := C.sizes
  have keep : ∀ {lf : Leaf} {st1 : MachineState}, lf.Holds (A.envAt X.k (gh X.c vs) st.data) X.k st1 → keepAt lf.S = true → reg st1.data .r14 = reg X.c.m0 .r8 ∧ reg st1.data .r15 = X.P.tables := fun hl h ↦ by
    obtain ⟨r1, r2, -⟩ := leaf_regs hl h
    exact ⟨r1.trans h30, r2.trans h31⟩
  refine form_walk (A := A) (rs := rs) (bs := []) G hk C.parts.bld.body.rbp hw hrs (allOf_imp (fun r h ↦ ?_) _ hr) hp (hi ▸ C.pc) hA ⟨C.r14.trans h30.symm, C.r15.trans h31.symm, hregs⟩ hwords (by rw [hlb]; trivial) hal (by rw [hvr]; exact fun _ h ↦ absurd h List.not_mem_nil)
    (by rw [hbd]; rfl) rfl hret C.parts.bld.reach (allOf_imp (fun lf h ↦ ?_) lv cont)
  · obtain ⟨a, k, rfl, h0, h1⟩ := h
    exact win_seen G hk (C.held (by omega)).2 (by simp only; omega) (by omega)
  rcases h with ⟨ok, h⟩ | ⟨a, k, b, x, y, hreg, hak, hbk, ok, hy, h⟩ | ⟨o, f', ho, ok, h⟩
  · rw [Bool.and_eq_true] at ok
    refine ⟨8, [], depth X.c.m0, by omega, .inl ⟨ok.1, fun st1 hl hr1 k1 s1 ↦ h st1 hl fun hpc he ↦ ?_⟩⟩
    exact ⟨hpc, C.parts.quiet G s1 k1 hr1 rfl rfl, C.hdr.stay s1 rfl, C.buf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl, s1.word (os := [720]) rfl (.head _) C.len, (keep hl ok.2).1, (keep hl ok.2).2, he⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨um, uo⟩ := C.held (by omega)
    refine ⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 8 * b, 8 * b + 8, (u.ptr, 8 * u.cap.toNat), 8 * a, 8 * k, ok.1.1, uo, hreg, by simp only; omega, by omega, fun st1 hl hr1 k1 s1 q1 ↦ h st1 hl fun hpc he ↦ ?_⟩⟩
    have s2 := s1 _ parts_sub (not_parts hk um)
    obtain ⟨w, -⟩ := leaf_words hl ok.2 hreg
    simp only at w
    rw [hy] at w
    refine ⟨hpc, C.parts.step G s2 k1 (fun _ h ↦ h) hr1 rfl rfl, C.hdr.stay s2 rfl, C.buf.set (by omega) (fun i hi hx ↦ q1 i (by omega) (by omega)) fun i hi ↦ ?_, by rw [List.length_set]; exact s2.word (os := [720]) rfl (.head _) C.len, (keep hl ok.1.2).1, (keep hl ok.1.2).2, he⟩
    obtain rfl : i = 0 := by omega
    exact at_place w (by omega)
  · exact ⟨o, [], f', ho, .inl ⟨ok, fun st1 hl hr1 k1 s1 ↦ h st1 hl hr1 k1 s1⟩⟩

/-- **The call of `ipnsort<usize>`** on the whole list. -/
theorem sort_step {Sr : Nat} {R : MachineState → Prop} (G : Good X) (hs : UsizeSorts X.c.rt Sr) (hSr : Sr + 3840 + 112 ≤ X.c.S) (hk : KeptC X.c (depth X.c.m0 + 8) σ' X.lines (X.own (u.block 8 ++ grpBlocks v e gv rv)) st.data) (hb : Buf st.data.dmem u 1 oneR M)
    (hM : ∀ x ∈ M, x < 2 ^ 64) (h21 : 21 ≤ M.length) (hpc : st.pc = Kraken.label! ProverAsm.Contract.Sort.ipnsortUsizeLabel) (hdi : reg st.data .rdi = u.ptr) (hsi : reg st.data .rsi = BitVec.ofNat 64 M.length) (hr : Reaches X.s0 st)
    (cont : ∀ st' σ'' M', KeptC X.c (depth X.c.m0) σ'' X.lines (X.own (u.block 8 ++ grpBlocks v e gv rv)) st'.data → After X.c.m0 (ownWrites X.c) X.s0 st ProverAsm.Contract.Sort.ipnsortUsizeLabel [] (grpBlocks v e gv rv ++ X.rest) st' → Buf st'.data.dmem u 1 oneR M' → M'.Perm M →
      M'.Pairwise (· ≤ ·) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hle := hb.le
  have hsz := hb.size
  have um : (u.ptr, 8 * u.cap.toNat) ∈ u.block 8 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have uo : (u.ptr, 8 * u.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ um))
  have hnu := not_parts hk um
  obtain ⟨-, hw, -, -, hpos, hend⟩ := own_live hk uo
  simp only at hw hend
  have hin : ∀ {q}, InRange u.ptr (8 * M.length) q → InRange u.ptr (8 * u.cap.toNat) q := fun h ↦ by unfold InRange at h ⊢; omega
  have hnw : NoWrap u.ptr (8 * M.length) := by unfold NoWrap at hw ⊢; omega
  refine callee_step G.H (Q := fun m' ↦ ProverAsm.Contract.Sort.SortPost X.c.rt Sr σ' UsizeAt 8 (List.Pairwise (· ≤ ·)) M st.data m' ∧ HoleKept st.data m') (E := fun _ ↦ False) hSr hk hpc (fun hrt hcr ↦ ?_) hr (fun _ _ hx ↦ hx.elim) fun m' ⟨hq, hh⟩ ↦ ?_
  · have := hs σ' M st.data ⟨hrt, fun i hi ↦ ?_, by rw [hsi]; exact ofNat_word (by omega), h21, by rw [hdi]; omega, by omega, ⟨fun r hx ↦ ?_, List.pairwise_singleton _ _⟩, hcr.2, hcr.1⟩
    · rw [← hpc] at this
      exact this.mono fun _ h ↦ .inl h
    · have h1 := getD_word hb hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ofNat_word (hM _ (List.getElem_mem hi))] at h1
      rw [hdi]
      exact usizeAt_of_wordAt h1 (hM _ (List.getElem_mem hi))
    · obtain rfl := List.mem_singleton.mp hx
      rw [hdi]
      refine ⟨⟨hnw, ?_⟩, fun i hi ↦ ?_, fun l hl i hi hq ↦ ?_⟩
      · exact Fragment.apart_of_disjoint (by simp only; omega) (Nat.succ_pos _) hnw (stack_wrap G.H hk.rsp hSr) fun q h1 h2 ↦ hk.own_stk G.H uo (hin h1) (callee_off G.H hk hSr h2)
      · exact hk.la.1 _ (hk.own.live _ uo) i (by simp only at hi ⊢; omega)
      · have := hk.run.1.2.2.2.1 _ (hk.own.live _ uo) l hl i hi
        exact this (hin hq)
  · obtain ⟨σ'', ys, hp, hlive, hno, hel, hperm, hsort, hdf⟩ := hq
    rw [hdi] at hp hno hel
    refine ⟨σ'', InRange u.ptr (8 * M.length), fun _ ↦ False, fun _ ↦ False, [], [], X.own (u.block 8 ++ grpBlocks v e gv rv), grpBlocks v e gv rv ++ X.rest, [], hp, hh, hdf, fun b ↦ by rw [hlive]; simp, fun _ h ↦ absurd h List.not_mem_nil,
      fun b hx ↦ ⟨parts_sub b hx, List.not_mem_nil⟩, fun q hq ↦ .inr (.inr (.inr ⟨_, uo, hnu, hin hq⟩)), fun q hq ho ↦ absurd ho (hno q hq), fun _ h ↦ h.elim, fun _ h ↦ absurd h List.not_mem_nil, fun b hx ↦ .inl ⟨hx, List.not_mem_nil⟩, own_nodup hk, fun st' e hk' ha _ ↦ ?_⟩
    subst e
    have hl := hperm.length_eq
    refine cont st' σ'' ys hk' ha ⟨by omega, hb.size, hb.ne, hb.al, fun w hw ↦ ?_⟩ hperm hsort
    have hwl : w < ys.length := by omega
    have h1 := recW_at (K := 1) (r := oneR) (l := ys) (i := w) (j := 0) hwl (by decide)
    rw [show 1 * w + 0 = w by omega] at h1
    rw [h1]
    show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 ys[w]).toNat
    rw [ofNat_word (hel w hwl).1]
    exact wordAt_of_usizeAt (hel w hwl)

#guard_axioms lst_walk
#guard_axioms sort_step

end

end ProverAsm.Bus.X64.Table.Prove.Form
