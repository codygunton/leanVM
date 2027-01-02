module

public import ProverAsm.Bus.X64.Sort.IpnU.ToRv
public import ProverAsm.Bus.X64.Sort.IpnU.ToTl
public import ProverAsm.Bus.X64.Sort.IpnU.Init
public import ProverAsm.Bus.X64.Sort.IpnU.WScan
public import ProverAsm.Bus.X64.Sort.IpnU.WFin
public import ProverAsm.Bus.X64.Sort.IpnU.WRv
public import ProverAsm.Bus.X64.Sort.IpnU.WTl

/-!
# `ipnsort<usize>`: a run over the whole slice

`fin_step`: a non-descending run returns, the slice sorted as it is; a strictly descending one starts the reverse.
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

/-- A swap's frame: the runtime's invariant kept, the bytes written in the slice. -/
theorem swap_inv (hpre : Pre elem rt S σ xs m0) {E : Env} {d : DataMem} {lim : List (Nat × Nat × Nat)}
    (hinv : rt.Inv σ E.mem0) (hso : SameOutside E.mem0 d (InLim E lim))
    (hlim : ∀ a, InLim E lim a → InRange (reg m0 .rdi) (8 * xs.length) a) : rt.Inv σ d :=
  rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => by
    obtain ⟨i, hi, rfl⟩ := inRange_elim' (hlim a ha)
    exact slice_not_own hpre hi ho

/-- The reverse returns, the slice the reversed run. -/
theorem rev_done (hpre : Pre elem rt S σ xs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP elem k S xs m0 c P g st)
    (hrs0 : c.rs[0]? = some (17, 8)) (hd : c.dirty = [(0, 0, 0)]) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 0 c.toCut Sy (.var 16) lim = true)
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdi) (8 * xs.length) a)
    (hdf : st'.data.df = false) (hinv : rt.Inv σ st'.data.dmem) (hdesc : Desc elem xs xs.length)
    (hv : ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) xs.reverse) : DonePS NoStop elem rt S σ xs m0 st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  exact .inl ⟨e1, e2, post_of hpre (Nat.zero_le S) hA hrs0 (by simp [hd, FrD]) hlim e3 hdf
    (hA.kept.trans (hm.kept_ro hA.wf)) e4 hinv hv (List.reverse_perm _)
    (pairwise_reverse_of_adj (Lt := fun x y => ¬elem.Le y x) (fun h => Nat.le_of_lt (Nat.lt_of_not_le h))
      elem.le_trans hdesc)⟩

/-- **From `fin`**: a non-descending run returns; a strictly descending one starts the reverse. -/
theorem fin_step (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP elem k S xs m0 (fin elem.H) (PFin elem rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DonePS NoStop elem rt S σ xs m0 st' ∨
      ∃ g', AtP elem k S xs m0 rv (PRv rt σ xs m0) g' st') st := by
  have hb := hA.p.1
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wFin ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (fin_ret hpre (Nat.zero_le S) hA hm hpc okFinRet wwFin0 hc.1))
  · have hd := fin_desc hpre hA hc.1
    have hb' := base_leaf hpre (Nat.zero_le S) hA rfl hb hm wwFin1 rfl
    exact .done _ (.inr ⟨_, to_rv hpre hA rfl hm hpc okFinRv (fun a h => absurd h (noLim (by decide))) rfl
      (rv_init hpre e5 e4 hb'.1 hb'.2.1 hd hb'.2.2)⟩)

end

end

end ProverAsm.Bus.X64.Sort.IpnU
