

let tiles = new Map<number, string>();
tiles.set(14, 'andc');
tiles.set(24, 'anda');

function clicki(i) {
    location.href='?level='+tiles.get(i);
}

function classNamei(i) {
    if(tiles.has(i)) return "visible"
    return "invisible"
}

function ndivs(n) {
    var re = [];
    for(let i = 0; i < n; i ++) {
        re.push(<div key={i} onClick={_ => clicki(i)} className={classNamei(i)}></div>)
    }
    return re
}


function LevelScreen() : React.JSX.Element {
  return (<>
      <div className="main">
        <div className="container">
          {ndivs(300)}
        </div>
      </div>
      </>
  )
}

export default LevelScreen