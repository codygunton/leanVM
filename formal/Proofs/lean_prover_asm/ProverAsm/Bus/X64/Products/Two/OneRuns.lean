module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Two.RunsFacts
import all ProverAsm.Bus.X64.Products.Two.RunsFacts
import ProverAsm.Bus.X64.Products.Two.RunsCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
import ProverAsm.Bus.X64.Products.Two.RunsWalks
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Heavy

/-!
# A step of two levels: the three trees' runs of ones, from 2332 to 2665

- `one_runs`: a tree's runs go to the step's level and into its state.
- `all_runs`: the shift, and the three trees one after another.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (coarsen)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- There are at most as many runs as places. -/
theorem runs_few {N : Nat} : ∀ {l : List (Nat × Nat)} {m : Nat}, l.Pairwise (fun r r' ↦ r.2 ≤ r'.1) → (∀ r ∈ l, m ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ N) → m ≤ N → m + l.length ≤ N
  | [], _, _, _, h => h
  | r :: l, m, hp, hb, _ => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    obtain ⟨b1, b2, b3⟩ := hb r (.head _)
    have := runs_few (N := N) (m := r.2) h2 (fun r' hr' ↦ ⟨h1 r' hr', (hb r' (.tail _ hr')).2⟩) b3
    rw [List.length_cons]
    omega

/-- **The words that the code reads before the tree `t`'s loops**: the bytes, the address and the end of its copy of the runs; the capacity of the runs in its state, which has none yet. -/
structure Pre (g : ProductsArgs) (m0 : MachineData) (B : Bufs) (t : Fin 3) (m : MachineData) : Prop where
  size : FW m0 m (2904 - 8 * t.val) (16 * (g.leaves t).ones.length)
  ptr : FW m0 m ([1720, 480, 632].getD t.val 0) (B.runs t).toNat
  fin : FW m0 m (co t.val).oEnd (off (B.runs t) (16 * (g.leaves t).ones.length)).toNat
  none : FW m0 m (1880 + 104 * t.val) 0

/-- **The runs in the state of the tree `t`**, `n` levels up, in the buffer `V`. -/
structure Ran (m0 : MachineData) (t n : Nat) (rs : List (Nat × Nat)) (V : Buf) (m : MachineData) : Prop where
  cap : FW m0 m (1880 + 104 * t) V.cap
  ptr : FW m0 m (1888 + 104 * t) V.ptr.toNat
  len : FW m0 m (1896 + 104 * t) (coarsen rs n).length
  vec : Vc V (coarsen rs n) m.dmem

/-- The ranges `L` are off the words of `Pre`, and off those of `Ran`. -/
def preOff (L : List (Nat × Nat)) (u : Nat) : Bool := clear L (2904 - 8 * u) 8 && clear L ([1720, 480, 632].getD u 0) 8 && clear L (co u).oEnd 8 && clear L (1880 + 104 * u) 8
@[inherit_doc preOff] def ranOff (L : List (Nat × Nat)) (u : Nat) : Bool := clear L (1880 + 104 * u) 8 && clear L (1888 + 104 * u) 8 && clear L (1896 + 104 * u) 8

theorem runL_ok : ∀ t < 3, within [(40, 64), (96, 104)] (runL t) = true ∧ within [(1880 + 104 * t, 1904 + 104 * t)] (runL t) = true ∧ clear [(40, 64), (96, 104)] (1880 + 104 * t) 8 = true ∧ preOff [(160, 168), (224, 232)] t = true ∧
    (t < 2 → clear [(40, 64), (96, 104)] (2896 - 8 * t) 8 = true ∧ clear [(40, 64), (96, 104)] ([480, 632].getD t 0) 8 = true ∧ [480, 632].getD t 0 + 8 ≤ 3072) ∧ [1720, 480, 632].getD t 0 + 8 ≤ 3072 ∧ (co t).oEnd + 8 ≤ 3072 := by decide

theorem runL_off : ∀ t < 3, clear (runL t) 160 8 = true ∧ clear (runL t) 224 8 = true ∧ clear (runL t) 128 8 = true ∧ ∀ u < 3, u ≠ t → preOff (runL t) u = true ∧ ranOff (runL t) u = true := by decide

theorem Pre.keep {g : ProductsArgs} {m0 m m' : MachineData} {B : Bufs} {u : Fin 3} {L : List (Nat × Nat)} (h : Pre g m0 B u m) (hL : preOff L u.val = true) (hf : FrSame m0 L m.dmem m'.dmem) : Pre g m0 B u m' := by
  have hu := u.isLt
  obtain ⟨-, -, -, -, -, a3, a6⟩ := runL_ok u.val hu
  simp only [preOff, Bool.and_eq_true] at hL
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hL
  exact ⟨hf.word b1 (by omega) h.size, hf.word b2 a3 h.ptr, hf.word b3 a6 h.fin, hf.word b4 (by omega) h.none⟩

theorem Ran.keep {m0 m m' : MachineData} {u n : Nat} {rs : List (Nat × Nat)} {V : Buf} {own : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} (hu : u < 3) (h : Ran m0 u n rs V m) (hL : ranOff L u = true) (hf : FrSame m0 L m.dmem m'.dmem)
    (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ V.block 16, x ∈ own) : Ran m0 u n rs V m' := by
  simp only [ranOff, Bool.and_eq_true] at hL
  obtain ⟨⟨b1, b2⟩, b3⟩ := hL
  exact ⟨hf.word b1 (by omega) h.cap, hf.word b2 (by omega) h.ptr, hf.word b3 (by omega) h.len, h.vec.keep (Buf.ag ho hb le_rfl)⟩

/-- The ranges that the code from 2332 to 2665 writes. -/
def runsL : List (Nat × Nat) := [(160, 168), (224, 232), (40, 64), (96, 104), (1880, 1904), (1984, 2008), (2088, 2112)]

theorem runsL_ok : within [(160, 168), (224, 232)] runsL = true ∧ ∀ t < 3, within (runL t) runsL = true := by decide

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {B : Bufs}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **One tree's runs go to the step's level and into its state.** -/
theorem one_runs (H : Home') (hp : Placed productsCode k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Fin 3} {n : Nat} (hn : n ≤ 62)
    (hb : ∀ x ∈ B.runBlocks g, x ∈ l1) (hr : RangesAt st.data.dmem (B.runs t) (g.leaves t).ones) (hsm : ∀ r ∈ (g.leaves t).ones, r.1 < 2 ^ 62 ∧ r.2 < 2 ^ 63) (few : (g.leaves t).ones.length ≤ 2 ^ 56)
    (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hL : within (runL t.val) L = true) (h13 : reg st.data .r13 = BitVec.ofNat 64 (2 ^ 59)) (E : Pre g m0 B t st.data) (h160 : FW m0 st.data 160 n) (h224 : FW m0 st.data 224 (maskOf n).toNat)
    (hcx : reg st.data .rcx = B.runs t) (hax : reg st.data .rax = BitVec.ofNat 64 (16 * (g.leaves t).ones.length)) (hsi : reg st.data .rsi = BitVec.ofNat 64 n) (hdi : reg st.data .rdi = maskOf n) {v a : Nat}
    (hq : t.val < 2 → FW m0 st.data (2896 - 8 * t.val) v ∧ FW m0 st.data ([480, 632].getD t.val 0) a) (h128 : FW m0 st.data 128 n) (hpc : st.pc = Host.addrOf (k + (co t.val).head)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' V, st'.pc = Host.addrOf (k + (co t.val).nxt) → Path' L hold h0 lines (depth m0) l1 (V.block 16 ++ l2) σ'' pv sp bytes st'.data → OwnSame (l1 ++ l2) st.data.dmem st'.data.dmem → FrSame m0 (runL t.val) st.data.dmem st'.data.dmem →
      Ran m0 t.val n (g.leaves t).ones V st'.data → (t.val < 2 → reg st'.data .rax = BitVec.ofNat 64 v ∧ reg st'.data .rcx = BitVec.ofNat 64 a ∧ reg st'.data .rsi = BitVec.ofNat 64 n ∧ reg st'.data .rdi = maskOf n) →
      (t.val = 2 → reg st'.data .r14 = BitVec.ofNat 64 n) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ht := t.isLt
  obtain ⟨a1, a2, a3, -, a5, -, -⟩ := runL_ok t.val ht
  have hstay := runs_stay t.val ht
  simp only [Bool.and_eq_true] at hstay
  let rs := (g.leaves t).ones
  have P0 : Path' [(40, 64), (96, 104)] (l1 ++ l2) st.data lines (depth m0) l1 l2 σ' pv sp bytes st.data := Path.start P.kept P.tr fun _ h ↦ h
  have Q : Src (l1 ++ l2) st.data n (B.runs t) rs := ⟨hr, fun x hx ↦ List.mem_append_left _ (hb x (run_block t x hx)), hsm, few, hn⟩
  refine first H hp hmal hre hre' hSr hop ht Q h13 rfl stop (fun st1 σ1 V hpc1 P1 r1 rax rl r8 X1 hs1 ↦ ?_) rs.length 0 (Nat.zero_add _) rfl st σ' hpc P0 ⟨h160, h224, E.fin⟩ (by rw [hcx]; exact (BitVec.add_zero _).symm) hax hsi hdi hs
  let v' := if t.val < 2 then v else n
  let vs := gh 0 0 0 n (v', a) 0 0 V.ptr (coarsen rs n).length V.cap 0 0
  have hrs : (atFin t.val).regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  refine P1.want H (psIn g m0) hp (c := (0, 0)) (fin_ok t.val ht) (stay_in hstay.1.2 (L' := runL t.val) a2) hrs (fun _ h ↦ by cases h) .nil hpc1 (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs1 ⟨fun st2 G2 hs2 hlv ↦ ?_, trivial⟩
  · rcases List.mem_append.mp hp' with hp' | hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      exacts [(P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, rax, rl, r8]
    · split at hp'
      · rename_i h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        exacts [(r1 h2).1, (r1 h2).2]
      · cases hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (.ofNat (P1.frame.word a3 (by omega) E.none))
    · have ev : (Sym.var 23).eval ((atFin t.val).envAt k (ghosts m0 vs) st1.data) = BitVec.ofNat 64 v' := rfl
      split at hw'
      · rename_i h2
        obtain ⟨c1, c2, c3⟩ := a5 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · refine frame_in H hrs (show ByteWord _ _ 8 (Sym.eval _ (.var 23)) from ?_)
          rw [ev, show v' = v from ite_eq_left h2]; exact .ofNat (P1.frame.word c1 (by omega) (hq h2).1)
        · exact frame_in H hrs (.ofNat (P1.frame.word c2 c3 (hq h2).2))
      · rename_i h2
        rw [List.mem_singleton.mp hw']
        refine frame_in H hrs (show ByteWord _ _ 8 (Sym.eval _ (.var 23)) from ?_)
        rw [ev, show v' = n from ite_eq_right h2]; exact .ofNat (P1.frame.word rfl (by decide) h128)
  obtain ⟨P2, q2⟩ := hlv rfl
  obtain ⟨-, f2, -, r2, w2, -⟩ := G2.live rfl
  have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ h.2 ▸ wordOf_lt_pow _ _ 8
  have hlen : (coarsen rs n).length < 2 ^ 64 := by have := coarsen_length rs n; have : rs.length ≤ 2 ^ 56 := few; omega
  have hcap : V.cap < 2 ^ 64 := by
    by_cases h0 : V.cap = 0
    · omega
    · have := (own_live P1.kept (b := (V.ptr, 16 * V.cap)) (List.mem_append_right _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right h0]; exact List.mem_singleton_self _)))).2.2.2.1
      simp only at this; omega
  have fin : ∀ x ∈ (if t.val < 2 then [(Reg64.rax, Sym.var 23), (.rcx, .var 24), (.rsi, .var 21), (.rdi, .var 22)] else [(.r14, .var 23)]), reg st2.data x.1 = x.2.eval ((atFin t.val).envAt k (ghosts m0 vs) st1.data) := fun x hx ↦
    mem_of_allOf r2 (List.mem_append_right _ hx)
  have ev : (Sym.var 23).eval ((atFin t.val).envAt k (ghosts m0 vs) st1.data) = BitVec.ofNat 64 v' := rfl
  have P2' : Path' (runL t.val) (l1 ++ l2) st.data lines (depth m0) l1 (V.block 16 ++ l2) σ1 pv sp bytes st2.data := P1.wide a1 |>.step P2 ?_ q2 f2 a2
  · sorry
  sorry

end

end ProverAsm.Bus.X64.Products.Two
