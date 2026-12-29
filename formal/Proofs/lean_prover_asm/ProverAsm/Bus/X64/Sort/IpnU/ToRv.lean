module

public import ProverAsm.Bus.X64.Sort.IpnU.Facts

/-!
# `ipnsort<usize>`: a leaf at `rv`

`to_rv`: a leaf at `rv`, its aliases from the facts' ghosts.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section


section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- **A leaf at `rv`.** -/
theorem to_rv (hpre : Pre elem rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP elem k S xs m0 A P g st)
    (hd : A.dirty = [(0, 0, 0)]) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + rv.i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A rv 1 Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (reg m0 .rdi) (8 * xs.length) a)
    (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17) (hP : PRv rt σ xs m0 (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP elem k S xs m0 rv (PRv rt σ xs m0) (gOf σ' (A.envAt k g st.data)) st' := by
  obtain ⟨-, -, -, j, hj, -, h24, h23, -, -, -, h29, h26, h27⟩ := id hP
  obtain ⟨hnw, h60, hn⟩ := slice_ends hpre
  have hb1 : (rv.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base 1 = gOf σ' (A.envAt k g st.data) 26 := rfl
  have hb2 : (rv.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base 2 = gOf σ' (A.envAt k g st.data) 27 := rfl
  refine to_two hpre hA hd hm hpc hok hlim (o1 := 8 * (8 * j)) (o2 := 8 * (xs.length - 8 * j - 8)) (s := 64)
    (by decide) (by omega) (by omega) (by show [(_, 8), (_, 64), (_, 64)] = _; rw [h17, h26, h27]) rfl rfl
    (fun q hq => ?_) hP
  simp only [rv, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show gOf σ' (A.envAt k g st.data) 29 = _
    rw [hb1, h29, h26, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  · show (Sym.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 24) (.lit 8))).eval
      (rv.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) = _
    rw [ev_add, ev_mul, ev_var, ev_var, ev_lit, hb2, Coarsen.envAt_vars, Coarsen.envAt_vars, h23, h24, h27,
      show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl]
    bv_ring

end

end

end ProverAsm.Bus.X64.Sort.IpnU
