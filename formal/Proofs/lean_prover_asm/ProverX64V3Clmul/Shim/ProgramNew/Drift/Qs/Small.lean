module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Four
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Bidir
public import ProverAsm.Heavy

/-!
# `quicksort` on at most 32 entries

`ss_run`: from the small sort's cut `ss`, on a part `cur` of the slice of at most 32 entries, to the return, the
slice a permutation of `xs`; the partition loop ends there too. `qs_small`: `quicksort`'s contract on at most 32
entries (`QsSpecLe`), from the code alone. It takes 144 bytes of stack and calls nothing, so `drift::sort`'s eager
mode, which sorts its runs by it, does not depend on `quicksort`'s partition, which calls eager `drift::sort`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure04
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

theorem frameCut_entry : FrameCut entry := ⟨rfl, fun _ hq => absurd hq List.not_mem_nil⟩

/-- `n / 2`, by the code's shift. -/
theorem shr1_ofNat {n : Nat} (h : n < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [ProverAsm.Commit.X64.shr_toNat _ (by decide), ofNat_toNat' h, ofNat_toNat' (n := 1) (by omega),
    ofNat_toNat' (n := n / 2) (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Ent} {rm : List (BitVec 64 × Nat)}
  {m0 : MachineData} {k : Nat}

/-- **The small sort**, from `ss` to the return: `cur`, a part of the slice of at most 32 entries, sorted. -/
theorem ss_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hk : xs.length ≤ (reg m0 .rcx).toNat)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (SsQ xs m0)) g st) :
    Eventually (step1 Host.exe) (Done rt S σ xs m0) st := by
  obtain ⟨-, -, -, -, -, A, cur, B, hperm, hsl, e20, h21, h32⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx + BitVec.ofNat 64 (32 * 0) := (hA.fixed.regs .rdx).trans (BitVec.add_zero _).symm
  have e21 : g 21 = BitVec.ofNat 64 cur.length := of_toNat h21
  have hlen : A.length + cur.length + B.length = xs.length := by
    have := hperm.length_eq
    rwa [List.length_append, List.length_append] at this
  set E := ss.envAt k g st.data with hE
  have e22 : (shr1 lenS).eval E = BitVec.ofNat 64 (cur.length / 2) := by
    show BinOp.apply .shr .W64 (g 21) (BitVec.ofNat 64 1) = _
    rw [e21]
    exact shr1_ofNat (by omega)
  have hcd : ∀ {j : Nat}, j < 2 ^ 32 → (ltS lenS (.lit j)).eval E = decide (cur.length < j) := fun hj =>
    lt_vals e21 rfl (by omega) (by omega)
  have keep : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → writesWithin Sy [(0, 0, F)] = true →
      Slc m0 A cur B s.data.dmem := fun {s Sy} hm hw => by
    have hk := leaf_same hb hS hA frameCut_ss hm hw 0 0 0 0 0 0 fun w hw => absurd hw List.not_mem_nil
    exact ElemsAt.of_eq entAt_local hsl fun i hi =>
      hk.v i (by rwa [hperm.length_eq] at hi) (.inr (Nat.zero_le _))
  have fin : ∀ {s : MachineState}, (∃ g',
        At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g' s) →
      Eventually (step1 Host.exe) (Done rt S σ xs m0) s := fun ⟨_, h⟩ =>
    Eventually.bind (bm_run hp hb hS h) fun _ ⟨_, h⟩ => x_run hp hb hS h
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wSs ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- at most one entry
    exact x_run hp hb hS (leaf0 hb hS hA frameCut_ss frameCut_x rfl rfl rfl rfl rfl (List.mem_singleton_self _) hm hpc
      okSsX rfl rfl e18 ⟨_, hperm, keep hm wFr.2.1⟩)
  · -- fewer than 8
    have h2 : (ltS lenS (.lit 2)).eval E = false := hc.2.1
    rw [hcd (by decide), decide_eq_false_iff_not] at h2
    have hsm : Sm m0 xs A cur B (gOf σS1 E) := ⟨hperm, hk, h32, by omega, e20, e21, e22⟩
    have hsh : (shl5 (shr1 lenS)).eval E = BitVec.ofNat 64 (32 * (cur.length / 2)) := by
      show BinOp.apply .shl .W64 ((shr1 lenS).eval E) (BitVec.ofNat 64 5) = _
      rw [e22]
      exact shl5_ofNat (by omega)
    have e23 : gOf σS1 E 23 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + cur.length / 2)) := by
      show (add64 curS (shl5 (shr1 lenS))).eval E = _
      rw [ev_add64, hsh]
      exact add_c' (show curS.eval E = _ from e20) (by omega)
    have e24 : gOf σS1 E 24 = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2)) := by
      show (add64 (.var 3) (shl5 (shr1 lenS))).eval E = _
      rw [ev_add64, hsh]
      exact add_c' (show (Sym.var 3).eval E = _ from e3) (by omega)
    refine Eventually.bind (s1_run hp hb hS (leafW hb hS hA frameCut_ss frameCut_s1 rfl rfl (List.mem_singleton_self _)
      (ws := [⟨false, 32 * A.length, 32⟩, ⟨false, 32 * (A.length + cur.length / 2), 32⟩, ⟨true, 32 * 0, 32⟩,
        ⟨true, 32 * (cur.length / 2), 32⟩]) rfl hm hpc okSsS1 ?_ (fun w hw => ?_) ?_ (fun p hp => ?_)
      ⟨hsm, keep hm wFr.2.2.1, e23, e24⟩)) fun _ h => fin h
    · show [(g 17, 152), (g 18, 8), (g 20, 32), (gOf σS1 E 23, 32), (g 3, 32), (gOf σS1 E 24, 32)] = _
      rw [e17, e18, e20, e23, e3, e24]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨Nat.succ_pos _, by show 32 * A.length + 32 ≤ 32 * xs.length; omega⟩
      · exact ⟨Nat.succ_pos _, by show 32 * (A.length + cur.length / 2) + 32 ≤ 32 * xs.length; omega⟩
      · exact ⟨Nat.succ_pos _, by show 32 * 0 + 32 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
      · exact ⟨Nat.succ_pos _, by show 32 * (cur.length / 2) + 32 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
    · refine wins_app (l := [⟨false, 32 * A.length, 32⟩, ⟨false, 32 * (A.length + cur.length / 2), 32⟩])
        (r := [⟨true, 32 * 0, 32⟩, ⟨true, 32 * (cur.length / 2), 32⟩]) (List.pairwise_pair.mpr (.inr (.inl ?_)))
        (List.pairwise_pair.mpr (.inr (.inl ?_))) (fun w hw => ?_) fun w hw => ?_
      · show 32 * A.length + 32 ≤ 32 * (A.length + cur.length / 2)
        omega
      · show 32 * 0 + 32 ≤ 32 * (cur.length / 2)
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> rfl
    · have hal : s1.aliases = [(curS, 2, 0), (curH, 3, 0), (.var 3, 4, 0), (scrH, 5, 0)] := rfl
      rw [hal] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact al0 (j := 20) (n := 32) rfl rfl
      · exact al0 (j := 23) (n := 32) rfl rfl
      · exact al0 (j := 3) (n := 32) rfl rfl
      · exact al0 (j := 24) (n := 32) rfl rfl
  · -- from 8 on
    have h8 : (ltS lenS (.lit 8)).eval E = false := hc.1
    rw [hcd (by decide), decide_eq_false_iff_not] at h8
    have hsm : Sm m0 xs A cur B (gOf σS8 E) := ⟨hperm, hk, h32, by omega, e20, e21, e22⟩
    refine Eventually.bind (s8_run hp hb hS (leafW hb hS hA frameCut_ss frameCut_s8 rfl rfl (List.mem_singleton_self _)
      (ws := [⟨false, 32 * A.length, 128⟩]) rfl hm hpc okSsS8 ?_ (fun w hw => ?_) (List.pairwise_singleton _ _)
      (fun p hp => ?_) ⟨hsm, by omega, keep hm wFr.2.2.1⟩)) fun _ h => fin h
    · show [(g 17, 152), (g 18, 8), (g 20, 128)] = _
      rw [e17, e18, e20]
      rfl
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨Nat.succ_pos _, by show 32 * A.length + 128 ≤ 32 * xs.length; omega⟩
    · have hal : s8.aliases = [(curS, 2, 0)] := rfl
      rw [hal] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact al0 (j := 20) (n := 128) rfl rfl

/-- **`quicksort`'s contract on at most 32 entries**, from its code, with 144 bytes of stack; the limit does not
matter. -/
theorem qs_small (hp : Placed code k) (hS : F ≤ S) (L : Nat) : QsSpecLe rt S L 32 := by
  intro σ xs hn m0 hpre
  obtain ⟨rm, hb, -⟩ := pre_base hpre
  obtain ⟨-, -, hv, hlen, -, -, hk, -⟩ := id hpre
  have hl : Kraken.label! qsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hA : At2 k m0 F (Out σ S m0) (Hv m0) entry (Pq rt σ S m0 entry fun g _ => g 18 = gotAddr "memcpy")
      (Kit.g0 F m0) ⟨m0, Host.addrOf k⟩ := Kit.entry_at hb hS
  have e18 := hA.p.2.2.2.2.2
  have e4 : Kit.g0 F m0 4 = reg m0 .rsi := Kit.g0_reg .rsi
  have e5 : Kit.g0 F m0 5 = reg m0 .rdi := Kit.g0_reg .rdi
  have hc : (ltS (.var 4) (.lit 33)).eval (entry.envAt k (Kit.g0 F m0) m0) = true := by
    show CmpOp.apply .ult .W64 (Kit.g0 F m0 4) (BitVec.ofNat 64 33) = true
    rw [e4, of_toNat hlen, ult_ofNat (by omega) (by decide), decide_eq_true_eq]
    omega
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wEn ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hcd, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- the partition loop: more than 32 entries
    have h1 : (SBool.not (ltS (.var 4) (.lit 33))).eval (entry.envAt k (Kit.g0 F m0) m0) = true := hcd.1
    rw [ev_not, hc] at h1
    exact absurd h1 (by decide)
  · have hsame := leaf_same hb hS hA frameCut_entry hm wFr.1 0 0 0 0 0 0 fun w hw => absurd hw List.not_mem_nil
    refine ss_run hp hb hS hk (leaf0 hb hS hA frameCut_entry frameCut_ss rfl rfl rfl rfl rfl (List.mem_singleton_self _)
      hm hpc okEnSs rfl rfl e18 ⟨[], xs, [], ?_, ?_, ?_, ?_, hn⟩)
    · exact List.Perm.of_eq (by simp)
    · rw [List.append_nil, List.nil_append]
      exact ElemsAt.of_eq entAt_local hv fun i hi => hsame.v i hi (.inr (Nat.zero_le _))
    · exact e5.trans (BitVec.add_zero _).symm
    · show (Kit.g0 F m0 4).toNat = _
      rw [e4, hlen]

end

end

#guard_axioms qs_small

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
