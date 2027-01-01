module

public import ProverAsm.Bus.X64.Sort.IpnU.Arith
public import ProverAsm.Bus.X64.Sort.IpnKey.Scan

/-!
# `ipnsort<usize>`: the reverse's facts

`PRv`, `PTl`: the reverse's cuts' facts. `to_two`: a leaf at a cut of two element regions of the slice.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section


/-! ## The reverse's facts -/

section
variable (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- The reverse after `j` blocks, `8j + 8 ≤ 8 ⌊n / 16⌋`: R9 `v + 8n - 32` (ghost 23), R10 `-8j` (24), RAX `n / 2`
(25), RCX `8 ⌊n / 16⌋` (28) and RDX its negation (30); the elements from `8j` (26, R8 at the fifth, 29) and from
`n - 8 - 8j` (27). -/
def PRv (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Desc elem xs xs.length ∧ ∃ j, j + 1 ≤ xs.length / 16 ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (revK xs (8 * j)) ∧ g 24 = -BitVec.ofNat 64 (8 * j) ∧
    g 23 = reg m0 .rdi + BitVec.ofNat 64 (8 * xs.length - 32) ∧ g 25 = BitVec.ofNat 64 (xs.length / 2) ∧
    g 28 = BitVec.ofNat 64 (8 * (xs.length / 16)) ∧ g 30 = -BitVec.ofNat 64 (8 * (xs.length / 16)) ∧
    g 29 = reg m0 .rdi + BitVec.ofNat 64 (8 * (8 * j) + 32) ∧ g 26 = reg m0 .rdi + BitVec.ofNat 64 (8 * (8 * j)) ∧
    g 27 = reg m0 .rdi + BitVec.ofNat 64 (8 * (xs.length - 8 * j - 8))

/-- The single elements after `t` swaps, `8 ⌊n / 16⌋ ≤ t < n / 2`: RSI `v + 8n - 8` (ghost 23), RDX `-t` (24), RAX
`-(n / 2)` (31); the elements `t` (26, RCX at it, 29) and `n - 1 - t` (27). -/
def PTl (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ Desc elem xs xs.length ∧ ∃ t, 8 * (xs.length / 16) ≤ t ∧ t < xs.length / 2 ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (revK xs t) ∧ g 24 = -BitVec.ofNat 64 t ∧
    g 23 = reg m0 .rdi + BitVec.ofNat 64 (8 * xs.length - 8) ∧ g 31 = -BitVec.ofNat 64 (xs.length / 2) ∧
    g 29 = reg m0 .rdi + BitVec.ofNat 64 (8 * t) ∧ g 26 = reg m0 .rdi + BitVec.ofNat 64 (8 * t) ∧
    g 27 = reg m0 .rdi + BitVec.ofNat 64 (8 * (xs.length - t - 1))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}


/-- The slice's end and its bound below `2^60` elements (`isize`). -/
theorem slice_ends (hpre : Pre elem rt S σ xs m0) :
    (reg m0 .rdi).toNat + 8 * xs.length < 2 ^ 64 ∧ xs.length < 2 ^ 60 ∧ 21 ≤ xs.length :=
  ⟨slice_end hpre, by have := hpre.2.2.2.2.2.1; omega, hpre.2.2.2.1⟩

/-- **A leaf at a cut of two element regions**: regions `1` and `2` the bytes `[o1, o1 + s)` and `[o2, o2 + s)` of the
slice. -/
theorem to_two (hpre : Pre elem rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP elem k S xs m0 A P g st)
    (hd : A.dirty = [(0, 0, 0)]) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ' A B 1 Sy lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (reg m0 .rdi) (8 * xs.length) a)
    {o1 o2 s : Nat} (hs : 0 < s) (ho : o1 + s ≤ o2) (ho2 : o2 + s ≤ 8 * xs.length)
    (hrs : B.regions (gOf σ' (A.envAt k g st.data)) =
      [(g 17, 8), (reg m0 .rdi + BitVec.ofNat 64 o1, s), (reg m0 .rdi + BitVec.ofNat 64 o2, s)])
    (hborn : B.born = []) (hbd : B.bounds = [])
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : Q (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP elem k S xs m0 B Q (gOf σ' (A.envAt k g st.data)) st' := by
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hv : NoWrap (reg m0 .rdi) (8 * xs.length) := by unfold NoWrap; have := slice_end hpre; omega
  refine hA.next hm hpc hok
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by rw [hrs, base17 hA]; rfl) hborn
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    hal (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => h.elim (fun h => .inr (by
      rcases inLim_append.mp h with h | h
      · exact absurd h (noLim (by rw [hd]; decide))
      · exact hlim a h)) .inr) hP
  · rw [hrs] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨hs, _, List.mem_singleton_self _, o1, by omega, rfl⟩
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨hs, _, List.mem_singleton_self _, o2, by omega, rfl⟩
  · rw [hrs] at hb hb2
    have ha : Apart (reg m0 .rdi + BitVec.ofNat 64 o1) s (reg m0 .rdi + BitVec.ofNat 64 o2) s := by
      unfold Apart; unfold NoWrap at hv
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    match r, r2, hb, hb2 with
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      exact ha
    | 2, 1, hb, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb hb2
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := And.intro hb hb2
      unfold Apart at ha ⊢; omega

end

end

end ProverAsm.Bus.X64.Sort.IpnU
